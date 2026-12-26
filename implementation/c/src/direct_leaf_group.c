#if defined(__AVX2__) && !defined(FALCON_SCALAR_DECODER)
#include <immintrin.h>
#endif
/* SamplerZAC draws two integers with the same reciprocal standard
 * deviation (isigma). Only the shared variant keeps a reserve counter. */
#include "direct_leaf.h"

typedef unsigned __int128 u128;

static inline uint64_t mulhi64(uint64_t a, uint64_t b)
{
    return (uint64_t)(((u128)a * b) >> 64);
}


static inline uint64_t read_chunk(const uint8_t *p,unsigned bytes) {
    uint64_t x=0;
#if FNDSA_LITTLE_ENDIAN
    memcpy(&x,p,bytes);
#else
    for(unsigned j=0;j<bytes;j++) x|=(uint64_t)p[j]<<(8*j);
#endif
    return x;
}

/* The high 14 bits of a prefix select one of 16384 table units.
 * Interval j (0 <= j < 36) belongs to the offset
 * 18 - floor(j/2), on the far side of the nearest integer for even j and on
 * the near side for odd j. It covers units starts[j] through
 * starts[j+1]-1 (16383 for j = 35); starts[j] = j for j <= 22. The interval
 * partition of a degree serves all centers. */
static const uint16_t leaf_starts_512[36] = {
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22,
    24, 28, 39, 66, 129, 266, 540, 1045, 1904, 3250, 5194, 7837, 11603
};
static const uint16_t leaf_starts_1024[36] = {
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22,
    24, 29, 42, 73, 144, 294, 587, 1116, 2001, 3369, 5322, 7965, 11708
};

/* Each descriptor stores the prefix relative to its interval start in
 * the low bits and (j odd ? 1 : -1) * (18 - floor(j/2)) in the high byte.
 * The decoders compare against the same public boundaries on every draw. */
enum { ROW_BITS = FALCON_PREFIX_BITS - 14 };
#if defined(__AVX2__) && !defined(FALCON_SCALAR_DECODER)
static inline __attribute__((always_inline)) void
decode_cells(uint8_t *p, const uint16_t *starts)
{
#ifndef FALCON_INDEPENDENT80
    const __m256i mask = _mm256_set1_epi32(0xfffff);
    const __m128i spread = _mm_setr_epi8(0, 1, 2, -1, 2, 3, 4, -1, 5, 6, 7, -1, 7, 8, 9, -1);
    const __m256i shifts = _mm256_setr_epi32(0, 4, 0, 4, 0, 4, 0, 4);
#endif
    for (unsigned z = 0; z < FALCON_GROUP_DRAWS; z += 8) {
#ifdef FALCON_INDEPENDENT80
        __m256i prefix = _mm256_cvtepu16_epi32(_mm_loadu_si128((const __m128i *)(p + 2*z)));
#else
        /* Eight prefixes occupy 20 bytes; each 16-byte load stays inside
         * the 376 random bytes. */
        const uint8_t *q = p + 5*z/2;
        __m128i lo = _mm_shuffle_epi8(_mm_loadu_si128((const __m128i *)q), spread);
        __m128i hi = _mm_shuffle_epi8(_mm_loadu_si128((const __m128i *)(q + 10)), spread);
        __m256i prefix = _mm256_and_si256(mask, _mm256_srlv_epi32(
            _mm256_inserti128_si256(_mm256_castsi128_si256(lo), hi, 1), shifts));
#endif
        __m256i cell = _mm256_srli_epi32(prefix, ROW_BITS);
        /* (index << 14) + start, first for intervals of one unit. */
        __m256i v = _mm256_min_epi32(cell, _mm256_set1_epi32(22));
        v = _mm256_add_epi32(_mm256_slli_epi32(v, 14), v);
        for (unsigned i = 23; i < 36; i++) {
            __m256i hit = _mm256_cmpgt_epi32(cell, _mm256_set1_epi32(starts[i] - 1));
            v = _mm256_add_epi32(v, _mm256_and_si256(hit,
                _mm256_set1_epi32(16384 + starts[i] - starts[i-1])));
        }
        __m256i index = _mm256_srli_epi32(v, 14);
        __m256i row = _mm256_sub_epi32(prefix,
            _mm256_slli_epi32(_mm256_and_si256(v, _mm256_set1_epi32(16383)), ROW_BITS));
        __m256i radius = _mm256_sub_epi32(_mm256_set1_epi32(18), _mm256_srli_epi32(index, 1));
        __m256i sign = _mm256_sub_epi32(_mm256_slli_epi32(
            _mm256_and_si256(index, _mm256_set1_epi32(1)), 1), _mm256_set1_epi32(1));
        __m256i offset = _mm256_sign_epi32(radius, sign);
        _mm256_storeu_si256((__m256i *)(p + FALCON_GROUP_CELL_OFFSET + 4*z),
                            _mm256_or_si256(_mm256_slli_epi32(offset, 24), row));
    }
}
#else
/* yes if bit is 1 and no if bit is 0. The barrier keeps the selection in
 * integer arithmetic. */
static inline uint32_t select32(uint32_t bit, uint32_t yes, uint32_t no)
{
    uint32_t mask = 0u - bit;
#if defined(__GNUC__)
    __asm__("" : "+r"(mask));
#endif
    return no ^ ((yes ^ no) & mask);
}

/* Intervals 0 through 21 span one table unit each. Compare against
 * the remaining 13 boundaries, starting with interval 23. */
static inline __attribute__((always_inline)) uint32_t
descriptor(uint32_t prefix, const uint16_t *starts)
{
    uint32_t cell = prefix >> ROW_BITS;
    uint32_t first = select32(cell < 22, cell, 22);
    uint32_t index = first, start = first;
    for (unsigned i = 23; i < 36; i++) {
        uint32_t hit = cell >= starts[i];
        index += hit;
        start += select32(hit, (uint32_t)starts[i] - starts[i - 1], 0);
    }
    /* The offset byte: radius on the near side, its two's complement
     * 256 - radius on the far side. */
    uint32_t radius = 18 - (index >> 1);
    uint32_t offset = select32(index & 1, radius, 256 - radius);
    return (offset << 24) | (prefix - (start << ROW_BITS));
}

static inline __attribute__((always_inline)) void
decode_cells(uint8_t *p, const uint16_t *starts)
{
    const unsigned pair_bytes = 2 * FALCON_PREFIX_BITS / 8;
    const uint32_t mask = (1u << FALCON_PREFIX_BITS) - 1;
    for (unsigned i = 0; i < FALCON_GROUP_PAIRS; i++) {
        uint64_t pair = read_chunk(p + pair_bytes*i, pair_bytes);
        uint32_t d[2];
        d[0] = descriptor((uint32_t)pair & mask, starts);
        d[1] = descriptor((uint32_t)(pair >> FALCON_PREFIX_BITS), starts);
        memcpy(p + FALCON_GROUP_CELL_OFFSET + 8*i, d, 8);
    }
}
#endif

void q64_decode_block(void *scratch, unsigned logn)
{
    /* The degree is public. */
    if (logn == 10) decode_cells(scratch, leaf_starts_1024);
    else decode_cells(scratch, leaf_starts_512);
}

static inline int32_t draw_one(uint64_t scaled_v2, uint64_t scale,
        uint64_t mu, uint32_t cell,
#ifdef FALCON_INDEPENDENT80
        uint64_t low_word)
#else
        unsigned *used, const uint8_t *storage)
#endif
{
    uint64_t flip=mu>>63, d=(mu^(0-flip))+flip;
    uint64_t rel = cell & ((1u << FALCON_PREFIX_BITS) - 1);
    /* offset*2^58 - d/2^6 modulo 2^64 only needs the low six offset bits;
     * its absolute value is the Q58 distance to the chosen integer. */
    uint64_t signed_dist = ((uint64_t)(cell >> 24) << 58) - (d >> 6);
    uint64_t neg = 0 - (signed_dist >> 63);
    uint64_t dist = (signed_dist ^ neg) - neg;
    /* dist^2 Q52, scaled_v2 = v^2 / (2 log(2)) in Q64. */
    uint64_t y = mulhi64(mulhi64(dist,dist),scaled_v2);
    unsigned power = (unsigned)(y>>52);
    uint64_t frac = (y & ((UINT64_C(1)<<52)-1))<<12;
    /* 2^(-t/32) for t = frac/2^64 by a degree-5 polynomial in Q64, then
     * five squarings give 2^-t. */
    uint64_t q0 = UINT64_C(18446744073709550324) - mulhi64(frac,UINT64_C(399572145162490215));
    uint64_t q2 = UINT64_C(4327536027821671) - mulhi64(frac,UINT64_C(31246030782652));
    uint64_t q4 = UINT64_C(169195038448) - mulhi64(frac,UINT64_C(725120990));
    uint64_t s = mulhi64(frac,frac);
    uint64_t u = q0 + mulhi64(s,q2 + mulhi64(s,q4));
    u = mulhi64(u,u);
    u = mulhi64(u,u);
    u = mulhi64(u,u);
    u = mulhi64(u,u);
    u = mulhi64(u,u);
    uint64_t m=mulhi64(scale,u);
    /* Split floor(m * 2^(prefix_bits - power)) into a high part and a
     * low word. Limit the shifts to 0..63 and mask out underflow. */
#ifdef FALCON_INDEPENDENT80
    uint64_t cut_hi = (m >> ((power + 48) & 63)) & (0-(uint64_t)(power < 16));
    uint64_t endpoint_low_word = m >> ((power - 16) & 63);
    uint64_t left = m << ((16 - power) & 63);
#else
    uint64_t cut_hi = (m >> ((power + 44) & 63)) & (0-(uint64_t)(power < 20));
    uint64_t endpoint_low_word = m >> ((power - 20) & 63);
    uint64_t left = m << ((20 - power) & 63);
#endif
#if defined(__x86_64__)
    __asm__("cmpl %3,%1; cmovbq %2,%0" : "+r"(endpoint_low_word)
            : "r"(power), "r"(left), "i"(FALCON_PREFIX_BITS) : "cc");
#else
    uint64_t select_left = 0-(uint64_t)(power < FALCON_PREFIX_BITS);
    __asm__("" : "+r"(select_left));
    endpoint_low_word ^= (left ^ endpoint_low_word) & select_left;
#endif
#ifdef FALCON_INDEPENDENT80
    uint64_t cut_lo = endpoint_low_word & (0-(uint64_t)(power < 80));
    unsigned take = (rel < cut_hi) | ((rel == cut_hi) & (low_word < cut_lo));
#else
    uint64_t cut_lo = endpoint_low_word & (0-(uint64_t)(power < 84));
    unsigned equal=(rel==cut_hi);
    uint64_t tail=UINT64_MAX;
    uint64_t t0=read_chunk(storage+320,8);
#if defined(__x86_64__)
    __asm__("cmpl %2, %1; cmoveq %3, %0" : "+r"(tail) : "r"(*used),"i"(0),"r"(t0) : "cc");
#else
    uint64_t m0=0-(uint64_t)(*used==0);
    __asm__("" : "+r"(m0)); tail^=(tail^t0)&m0;
#endif
    uint64_t t1=read_chunk(storage+328,8);
#if defined(__x86_64__)
    __asm__("cmpl %2, %1; cmoveq %3, %0" : "+r"(tail) : "r"(*used),"i"(1),"r"(t1) : "cc");
#else
    uint64_t m1=0-(uint64_t)(*used==1);
    __asm__("" : "+r"(m1)); tail^=(tail^t1)&m1;
#endif
    uint64_t t2=read_chunk(storage+336,8);
#if defined(__x86_64__)
    __asm__("cmpl %2, %1; cmoveq %3, %0" : "+r"(tail) : "r"(*used),"i"(2),"r"(t2) : "cc");
#else
    uint64_t m2=0-(uint64_t)(*used==2);
    __asm__("" : "+r"(m2)); tail^=(tail^t2)&m2;
#endif
    uint64_t t3=read_chunk(storage+344,8);
#if defined(__x86_64__)
    __asm__("cmpl %2, %1; cmoveq %3, %0" : "+r"(tail) : "r"(*used),"i"(3),"r"(t3) : "cc");
#else
    uint64_t m3=0-(uint64_t)(*used==3);
    __asm__("" : "+r"(m3)); tail^=(tail^t3)&m3;
#endif
    uint64_t t4=read_chunk(storage+352,8);
#if defined(__x86_64__)
    __asm__("cmpl %2, %1; cmoveq %3, %0" : "+r"(tail) : "r"(*used),"i"(4),"r"(t4) : "cc");
#else
    uint64_t m4=0-(uint64_t)(*used==4);
    __asm__("" : "+r"(m4)); tail^=(tail^t4)&m4;
#endif
    uint64_t t5=read_chunk(storage+360,8);
#if defined(__x86_64__)
    __asm__("cmpl %2, %1; cmoveq %3, %0" : "+r"(tail) : "r"(*used),"i"(5),"r"(t5) : "cc");
#else
    uint64_t m5=0-(uint64_t)(*used==5);
    __asm__("" : "+r"(m5)); tail^=(tail^t5)&m5;
#endif
    uint64_t t6=read_chunk(storage+368,8);
#if defined(__x86_64__)
    __asm__("cmpl %2, %1; cmoveq %3, %0" : "+r"(tail) : "r"(*used),"i"(6),"r"(t6) : "cc");
#else
    uint64_t m6=0-(uint64_t)(*used==6);
    __asm__("" : "+r"(m6)); tail^=(tail^t6)&m6;
#endif
    /* An exhausted reserve leaves the all-ones word, which never fits. */
    unsigned fits=tail<cut_lo;
    *used+=equal;
    unsigned take=(rel<cut_hi)|(equal&fits);
#endif
    int32_t offset = (int32_t)((cell >> 24) ^ 128u) - 128;
    int32_t chosen = offset & -(int32_t)take;
    return (int32_t)flip + ((chosen ^ -(int32_t)flip) + (int32_t)flip);
}


void q64_draw_pair(uint64_t isigma, const uint64_t mu[2], int32_t out[2],
                   void *scratch, unsigned slot)
{
    uint8_t *p = scratch;
#ifdef FALCON_INDEPENDENT80
    const uint8_t *low = p + FALCON_GROUP_PREFIX_BYTES + 16*slot;
#else
    unsigned used;
    memcpy(&used, p + FALCON_GROUP_RANDOM_BYTES, sizeof used);
#endif
    const uint8_t *cells = p + FALCON_GROUP_CELL_OFFSET + 8*slot;
    uint64_t v2 = mulhi64(isigma, isigma);
    uint64_t scaled = mulhi64(v2, UINT64_C(13306513097844322492));
    uint64_t scale = mulhi64(isigma, UINT64_C(7359186146747302452));
#if defined(__GNUC__) && !defined(__clang__) && defined(__x86_64__)
    _Pragma("GCC unroll 2")
#elif defined(__clang__)
    _Pragma("clang loop unroll(full)")
#endif
    for (unsigned j = 0; j < 2; j++) {
        uint32_t cell;
        memcpy(&cell, cells + 4*j, 4);
#ifdef FALCON_INDEPENDENT80
        out[j] = draw_one(scaled, scale, mu[j], cell, read_chunk(low + 8*j, 8));
#else
        out[j] = draw_one(scaled, scale, mu[j], cell, &used, p);
#endif
    }
#ifndef FALCON_INDEPENDENT80
    memcpy(p + FALCON_GROUP_RANDOM_BYTES, &used, sizeof used);
#endif
}
