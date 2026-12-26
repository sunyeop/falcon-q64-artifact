/* The spectrum of the key expansion (E2). The Gram polynomial
 * a = f f* + g g* goes through Pornin's real self-adjoint FFT on rx words
 * (Q32.64), each public constant product corrected by a 32-bit tail; the
 * cross polynomial B = F f* + G g* through the complex FFT on Q64 words,
 * each scalar real product rounded to Q64 before an addition. The root
 * components are B'_c/a' with Pornin's normalized Newton reciprocal
 * (newton_root.h). */
#include "candidate.h"
#include "tables.h"
#include "params.h"
#include "prepare.h"
#include "sign_inner.h"
#include "selfadj_tail.h"
#include <string.h>
#include "wide.h"
#include "newton_root.h"

static const q64_i128 UNIT = (q64_i128)1 << 64;

/* A compiler hint, not a change of the arithmetic: Clang's loop vectorizer
 * makes the two join loops of fft_to slower in the AVX2 build, so they stay
 * scalar there. Other compilers ignore it. */
#if defined(__clang__)
#define SCALAR_LOOP _Pragma("clang loop vectorize(disable)")
#else
#define SCALAR_LOOP
#endif

/* The Q32.64 constants 1/(2 cos phi) of Pornin's table (sign_xpoly.c). */
extern const rx fndsa_RNJ[];

/* rx_mul(x, r) for a public constant r, plus the correction
 * t = floor((k*b + 2^31) / 2^32) in the least significant Q64 unit, where
 * k is the signed top limb of x and b = RN((s - r) * 2^96) the tail of the
 * exact constant s (tools/e2_tail_table.py). |k*b| < 2^62, so the shifted
 * operand below is nonnegative and below 2^64; |t| <= 2^30. */
static inline void mul_public(rx d, const rx x, const rx r, int32_t tail)
{
    rx_mul(d, x, r);
    const int64_t k = (int64_t)x[2] - (int64_t)((uint64_t)(x[2] >> 31) << 32);
    const uint64_t z = (uint64_t)(k * tail) + ((uint64_t)1 << 31) + ((uint64_t)1 << 62);
    const uint64_t t = (z >> 32) - ((uint64_t)1 << 30);
    const rx w = {(uint32_t)t, (uint32_t)(t >> 32), (uint32_t)(t >> 32)};
    rx_add(d, d, w);
}

/* Pornin's xpoly_FFT_int32_selfadj (sign_xpoly.c of c-fn-dsa 10e9c031) for
 * degree 2^logn, logn = 9 or 10, with the corrected constant products and
 * the doubling written as an addition. a holds the first n/2 coefficients
 * of the self-adjoint polynomial; it may be the last 4*(n/2) bytes of d,
 * which the call overwrites. d receives the n/2 real values. Every
 * intermediate value is below 2^30 in magnitude for |a_i| <= 16822. */
static void selfadj_fft(unsigned logn, rx *d, const int32_t *a)
{
    size_t n = (size_t)1 << logn;
    size_t hn = n >> 1;
    size_t qn = hn >> 1;

    int32_t *aa = (int32_t *)(void *)(d + hn) - hn;
    if (a != aa) {
        memmove(aa, a, hn * sizeof(int32_t));
    }

    /* Even/odd splits, multiplying the odd half by X + 1. */
    for (unsigned lk = 0; lk < (logn - 2); lk ++) {
        size_t k = (size_t)1 << lk;
        size_t dk = k << 1;
        for (size_t i = hn - dk; i > 0; i -= dk) {
            for (size_t j = 0; j < k; j ++) {
                aa[i + j + k] += aa[i + j - k];
            }
        }
        for (size_t j = 0; j < k; j ++) {
            aa[j + k] += aa[j + k];
        }
    }

    for (size_t j = 0; j < hn; j ++) {
        rx_of32(d[j], aa[j]);
    }

    /* The final split and the first merge as one product by sqrt(2). */
    for (size_t j = 0; j < qn; j ++) {
        static const rx RX_SQRT2 = { 4089235721, 1779033703, 1 };
        rx xz;
        mul_public(xz, d[j + qn], RX_SQRT2, Q64_SQRT2_TAIL);
        rx_sub(d[j + qn], d[j], xz);
        rx_add(d[j], d[j], xz);
    }

    /* The remaining merges. */
    for (unsigned lm = 1; lm < (logn - 1); lm ++) {
        unsigned lk = logn - 2 - lm;
        size_t k = (size_t)1 << lk;
        size_t m = (size_t)1 << lm;
        for (size_t j = 0; j < m; j ++) {
            size_t mj = j << (lk + 1);
            const uint32_t *prz = fndsa_RNJ[j + m];
            const int32_t tail = q64_rnj_tail[j + m];
            for (size_t i = 0; i < k; i ++) {
                rx xz;
                mul_public(xz, d[mj + i + k], prz, tail);
                rx_sub(d[mj + i + k], d[mj + i], xz);
                rx_add(d[mj + i], d[mj + i], xz);
            }
        }
    }
}

/* An rx word as a Q64 word (sign extension, exact). */
static inline q64_i128 rx_word(const rx x)
{
    const uint64_t low = (uint64_t)x[0] | ((uint64_t)x[1] << 32);
    const uint64_t high = (uint64_t)x[2] | (((uint64_t)0 - ((uint64_t)x[2] >> 31)) << 32);
    return (q64_i128)(((q64_u128)high << 64) | low);
}

/* R(x*twiddle). Twiddles lie strictly between -1 and 1. Write
 * x = high*UNIT + low. The low limb of low*twiddle determines all
 * rounding bits of the floor of this product. */
static inline q64_i128 mul_twiddle(q64_i128 x, q64_i128 twiddle)
{
    const uint64_t low = (uint64_t)twiddle;
    const int64_t x_high = (int64_t)((q64_u128)x >> 64);
    const q64_u128 p = (q64_u128)(uint64_t)x * low;
    const q64_u128 sign_mask = (q64_u128)0 - ((q64_u128)twiddle >> 127);
    const q64_i128 floor = (q64_i128)x_high * low + (uint64_t)(p >> 64)
                         - (q64_i128)((q64_u128)x & sign_mask);
    const uint64_t rem = (uint64_t)p;
    const uint64_t half = UINT64_C(1) << 63;
    return floor + q64_round_up(rem > half, rem == half, 0);
}

/* The complex FFT of the cross polynomial, two words per slot. In the
 * first rotation the inputs are integers and cos(pi/4)=sin(pi/4): each
 * component product is already exact on the Q64 grid. */
static inline void four_coefficients(q64_i128 *out, const int32_t *c,
                                     unsigned start, unsigned stride)
{
    const q64_i128 t = q64_wr[1];
    const q64_i128 a = UNIT * (int64_t)c[start];
    const q64_i128 b = UNIT * (int64_t)c[start + 2 * stride];
    const int64_t x = c[start + stride];
    const int64_t y = c[start + 3 * stride];
    const q64_i128 re = t * (x - y), im = t * (x + y);
    out[0] = a + re;
    out[1] = b + im;
    out[2] = a - re;
    out[3] = b - im;
}

static inline void join_frame(q64_i128 *out, const q64_i128 *scratch,
                              unsigned half, unsigned j)
{
    const q64_i128 c = q64_wr[half + j], s = q64_wi[half + j];
    const q64_i128 a = scratch[2 * j], b = scratch[2 * j + 1];
    const q64_i128 x = scratch[2 * half + 2 * j], y = scratch[2 * half + 2 * j + 1];
    const q64_i128 re = mul_twiddle(x, c) - mul_twiddle(y, s);
    const q64_i128 im = mul_twiddle(x, s) + mul_twiddle(y, c);
    out[4 * j] = a + re;
    out[4 * j + 1] = b + im;
    out[4 * j + 2] = a - re;
    out[4 * j + 3] = b - im;
}

static inline void eight_coefficients(q64_i128 *out, const int32_t *c,
                                      unsigned start, unsigned stride)
{
    q64_i128 layer[8];
    four_coefficients(layer, c, start, 2 * stride);
    four_coefficients(layer + 4, c, start + stride, 2 * stride);
    join_frame(out, layer, 2, 0);
    join_frame(out, layer, 2, 1);
}

static void fft_to(q64_i128 *out, q64_i128 *scratch, const int32_t *c,
                   unsigned start, unsigned stride, unsigned slots)
{
    if (slots == 8) {
        eight_coefficients(scratch, c, start, 2 * stride);
        eight_coefficients(scratch + 8, c, start + stride, 2 * stride);
        SCALAR_LOOP
        for (unsigned j = 0; j < 4; ++j)
            join_frame(out, scratch, 4, j);
        return;
    }
    const unsigned half = slots / 2;
    const unsigned offset = 2 * half;
    fft_to(scratch, out, c, start, 2 * stride, half);
    fft_to(scratch + offset, out + offset, c, start + stride, 2 * stride, half);
    SCALAR_LOOP
    for (unsigned j = 0; j < half; ++j)
        join_frame(out, scratch, half, j);
}

/* Workspace layout (3n 16-byte words in all): the n/2 rx values of a in
 * bytes [0, 6n); the integer input occupies the last 2n bytes of that rx
 * area, bytes [4n, 6n) (q64_gram_input; the expansion uses n 32-bit words
 * from there, bytes [4n, 8n), as scratch for the inverse transform); then
 * the cross transform from word n (n words) and its scratch from word 2n
 * (n words). */
int32_t *q64_gram_input(unsigned n, q64_i128 *workspace)
{
    return (int32_t *)(void *)((rx *)(void *)workspace + n / 2) - n / 2;
}

int q64_hybrid_spectrum(unsigned n, const int32_t *gram, const int32_t *cross,
                        q64_i128 *diag, q64_i128 *root, q64_i128 *workspace)
{
    if (n != 512 && n != 1024)
        return 0;
    const unsigned slots = n / 2;
    rx *spectrum = (rx *)(void *)workspace;
    q64_i128 *b = workspace + n, *scratch = workspace + 2 * n;
    selfadj_fft(n == 512 ? 9 : 10, spectrum, gram);
    fft_to(b, scratch, cross, 0, 1, slots);
    unsigned bad = 0;
    const q64_i128 root_limit = (q64_i128)1 << FALCON_ROOT_LIMIT_LOG2;
    for (unsigned j = 0; j < slots; ++j) {
        const q64_i128 a = rx_word(spectrum[j]);
        const unsigned invalid = hybrid_bad_gram(a);
        const q64_u128 mask = (q64_u128)0 - invalid;
        const q64_u128 admitted = ((q64_u128)a & ~mask) | (((q64_u128)FALCON_Q << 64) & mask);
        bad |= invalid;
        diag[j] = a;
        const q64_newton_root d = newton_root_prepare(admitted);
        const q64_i128 re = newton_round_root(b[2 * j], &d);
        const q64_i128 im = newton_round_root(b[2 * j + 1], &d);
        root[j] = re;
        root[slots + j] = im;
        bad |= (re < -root_limit) | (re >= root_limit) | (im < -root_limit) | (im >= root_limit);
    }
    return bad == 0;
}
