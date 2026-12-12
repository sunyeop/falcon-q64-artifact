/* Eight independent Shoup butterflies in 32-bit lanes. All shuffles and
 * twiddle addresses depend only on the public transform stage. */
#include <immintrin.h>

#define AVX2_INLINE static inline __attribute__((always_inline,target("avx2")))
#define AVX2_ENTRY static __attribute__((target("avx2")))

AVX2_INLINE __m256i load8(const void *x)
{
    return _mm256_loadu_si256((const __m256i_u *)x);
}
AVX2_INLINE void store8(void *x, __m256i v)
{
    _mm256_storeu_si256((__m256i_u *)x, v);
}

/* mul_epu32 multiplies only the even dwords. The two products below
 * recover the high halves of all eight unsigned 32-by-32 products. */
AVX2_INLINE __m256i mulhi32(__m256i x, __m256i y)
{
    __m256i even = _mm256_mul_epu32(x, y);
    __m256i odd = _mm256_mul_epu32(_mm256_srli_epi64(x, 32), _mm256_srli_epi64(y, 32));
    return _mm256_blend_epi32(_mm256_srli_epi64(even, 32), odd, 0xaa);
}

AVX2_INLINE __m256i mul_tw8(__m256i x, __m256i w, __m256i shoup, __m256i p)
{
    return _mm256_sub_epi32(_mm256_mullo_epi32(x, w),
        _mm256_mullo_epi32(mulhi32(x, shoup), p));
}

AVX2_INLINE __m256i reduce8(__m256i x, __m256i p)
{
    return _mm256_min_epu32(x, _mm256_sub_epi32(x, p));
}

AVX2_INLINE void butterfly8(__m256i *low, __m256i *high, __m256i w,
    __m256i shoup, __m256i p, __m256i twice, int inv)
{
    __m256i u = reduce8(*low, twice);
    __m256i v = inv ? reduce8(*high, twice) : mul_tw8(*high, w, shoup, p);
    *low = _mm256_add_epi32(u, v);
    __m256i diff = _mm256_sub_epi32(_mm256_add_epi32(u, twice), v);
    *high = inv ? mul_tw8(diff, w, shoup, p) : diff;
}

/* Split sixteen consecutive words into the low and high legs of eight
 * butterflies, in memory order, including spans shorter than one vector. */
AVX2_INLINE void split8(__m256i a, __m256i b, size_t half, __m256i *lo, __m256i *hi)
{
    if (half == 4) {
        *lo = _mm256_permute2x128_si256(a, b, 0x20);
        *hi = _mm256_permute2x128_si256(a, b, 0x31);
        return;
    }
    if (half == 2) {
        *lo = _mm256_unpacklo_epi64(a, b);
        *hi = _mm256_unpackhi_epi64(a, b);
    } else {
        __m256 x = _mm256_castsi256_ps(a), y = _mm256_castsi256_ps(b);
        *lo = _mm256_castps_si256(_mm256_shuffle_ps(x, y, _MM_SHUFFLE(2,0,2,0)));
        *hi = _mm256_castps_si256(_mm256_shuffle_ps(x, y, _MM_SHUFFLE(3,1,3,1)));
    }
    *lo = _mm256_permute4x64_epi64(*lo, 0xd8);
    *hi = _mm256_permute4x64_epi64(*hi, 0xd8);
}

AVX2_INLINE void join8(uint32_t *data, __m256i lo, __m256i hi, size_t half)
{
    __m256i a = lo, b = hi;
    if (half == 2) {
        a = _mm256_unpacklo_epi64(lo, hi);
        b = _mm256_unpackhi_epi64(lo, hi);
    } else if (half == 1) {
        a = _mm256_unpacklo_epi32(lo, hi);
        b = _mm256_unpackhi_epi32(lo, hi);
    }
    store8(data, _mm256_permute2x128_si256(a, b, 0x20));
    store8(data + 8, _mm256_permute2x128_si256(a, b, 0x31));
}

AVX2_INLINE void short_stage8(uint32_t *a, size_t n, const twiddle *tw,
    size_t half, __m256i p, __m256i twice, int inv)
{
    for (size_t k = 0; k < n; k += 16, tw += 8 / half) {
        __m256i w, shoup, lo, hi;
        if (half == 1) {
            split8(load8(tw), load8(tw + 4), 1, &w, &shoup);
        } else if (half == 2) {
            __m256i coeff = load8(tw);
            w = _mm256_permutevar8x32_epi32(coeff, _mm256_setr_epi32(0,0,2,2,4,4,6,6));
            shoup = _mm256_permutevar8x32_epi32(coeff, _mm256_setr_epi32(1,1,3,3,5,5,7,7));
        } else {
            w = _mm256_set_m128i(_mm_set1_epi32(tw[1].value), _mm_set1_epi32(tw[0].value));
            shoup = _mm256_set_m128i(_mm_set1_epi32(tw[1].quotient), _mm_set1_epi32(tw[0].quotient));
        }
        split8(load8(a+k), load8(a+k+8), half, &lo, &hi);
        butterfly8(&lo, &hi, w, shoup, p, twice, inv);
        join8(a+k, lo, hi, half);
    }
}

AVX2_INLINE void stage8(uint32_t *a, size_t n, const twiddle *tw,
    size_t half, __m256i p, __m256i twice, int inv)
{
    if (half < 8) {
        if (half == 1) short_stage8(a, n, tw, 1, p, twice, inv);
        else if (half == 2) short_stage8(a, n, tw, 2, p, twice, inv);
        else short_stage8(a, n, tw, 4, p, twice, inv);
        return;
    }
    for (size_t base = 0; base < n; base += 2*half, ++tw) {
        __m256i w = _mm256_set1_epi32(tw->value);
        __m256i shoup = _mm256_set1_epi32(tw->quotient);
        for (size_t k = 0; k < half; k += 8) {
            uint32_t *left = a+base+k, *right = left+half;
            __m256i lo = load8(left), hi = load8(right);
            butterfly8(&lo, &hi, w, shoup, p, twice, inv);
            store8(left, lo);
            store8(right, hi);
        }
    }
}

AVX2_ENTRY void forward_avx2(uint32_t *a, size_t n, uint32_t p, const twiddle *table)
{
    __m256i prime = _mm256_set1_epi32(p), twice = _mm256_set1_epi32(2*p);
    for (size_t half = n/2, m = 1; half; half /= 2, m *= 2)
        stage8(a, n, table+m, half, prime, twice, 0);
    for (size_t k = 0; k < n; k += 8)
        store8(a+k, reduce8(reduce8(load8(a+k), twice), prime));
}

AVX2_ENTRY void inverse_avx2(uint32_t *a, size_t n, uint32_t p, const twiddle *table)
{
    __m256i prime = _mm256_set1_epi32(p), twice = _mm256_set1_epi32(2*p);
    for (size_t half = 1, m = n/2; m; half *= 2, m /= 2)
        stage8(a, n, table+m, half, prime, twice, 1);
    twiddle scale = inverse_scale(n);
    __m256i w = _mm256_set1_epi32(scale.value);
    __m256i shoup = _mm256_set1_epi32(scale.quotient);
    for (size_t k = 0; k < n; k += 8)
        store8(a+k, reduce8(mul_tw8(load8(a+k), w, shoup, prime), prime));
}
#undef AVX2_INLINE
#undef AVX2_ENTRY

