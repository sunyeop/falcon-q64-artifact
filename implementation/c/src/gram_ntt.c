/* Shoup NTT helpers of the key expansion. Included by candidate_hybrid.c. */
#include <stddef.h>
#include <stdint.h>
#include "inner.h"

enum { Q = 12289 };
typedef struct { uint32_t value, quotient; } twiddle;
#include "ntt_tables.h"

/* All residue arithmetic fits uint32_t. Subtraction may wrap deliberately. */
static inline uint32_t reduce(uint32_t x, uint32_t p)
{
    uint32_t d = x - p;
    return d + (-(d >> 31) & p);
}

static inline uint32_t product(uint32_t x, twiddle tw, uint32_t p)
{
    uint32_t q = (uint32_t)(((uint64_t)x * tw.quotient) >> 32);
    return x * tw.value - q * p;
}

/* n^{-1} mod q equals q - (q-1)/n for both degrees. The generic inverse is
 * only used modulo q (the q^2 inverse uses lift_scale). Precompute Shoup
 * factors to avoid division of a secret numerator. */
static inline twiddle inverse_scale(size_t n)
{
#define INV_SCALE(mod, deg) ((mod) - ((mod) - 1) / (deg))
#define INV_TW(mod, deg) { INV_SCALE(mod, deg), (uint32_t)(((uint64_t)INV_SCALE(mod, deg) << 32) / (mod)) }
    static const twiddle scales[2] = { INV_TW(Q, 512), INV_TW(Q, 1024) };
#undef INV_TW
#undef INV_SCALE
    return scales[n == 1024];
}

#if FNDSA_AVX2 && (defined(__GNUC__) || defined(__clang__)) && (defined(__x86_64__) || defined(__i386__))
#define GRAM_AVX2 1
#include "gram_ntt_avx2.h"

/* Baseline builds may include separately targeted AVX2 routines. */
static inline int use_gram_avx2(void)
{
#if defined(__AVX2__)
    return 1;
#else
    return __builtin_cpu_supports("avx2") != 0;
#endif
}
#else
#define GRAM_AVX2 0
#endif

static void forward_scalar(uint32_t *a, size_t n, uint32_t p, const twiddle *table)
{
    for (size_t m = 1, len = n; m < n; m *= 2, len /= 2) {
        for (size_t i = 0; i < m; ++i) {
            uint32_t *b = a + i * len;
            twiddle tw = table[m + i];
            for (size_t k = 0; k < len / 2; ++k) {
                uint32_t u = reduce(b[k], 2 * p);
                uint32_t v = product(b[k + len / 2], tw, p);
                b[k] = u + v;
                b[k + len / 2] = u + 2 * p - v;
            }
        }
    }
    for (size_t i = 0; i < n; ++i)
        a[i] = reduce(reduce(a[i], 2 * p), p);
}

static void inverse_scalar(uint32_t *a, size_t n, uint32_t p, const twiddle *table)
{
    for (size_t m = n / 2, len = 2; m > 0; m /= 2, len *= 2) {
        for (size_t i = 0; i < m; ++i) {
            uint32_t *b = a + i * len;
            twiddle tw = table[m + i];
            for (size_t k = 0; k < len / 2; ++k) {
                uint32_t u = reduce(b[k], 2 * p);
                uint32_t v = reduce(b[k + len / 2], 2 * p);
                b[k] = u + v;
                b[k + len / 2] = product(u + 2 * p - v, tw, p);
            }
        }
    }
    twiddle scale = inverse_scale(n);
    for (size_t i = 0; i < n; ++i)
        a[i] = reduce(product(a[i], scale, p), p);
}

static void forward(uint32_t *a, size_t n, uint32_t p, const twiddle *table)
{
#if GRAM_AVX2
    if (use_gram_avx2()) {
        forward_avx2(a, n, p, table);
        return;
    }
#endif
    forward_scalar(a, n, p, table);
}

static void inverse(uint32_t *a, size_t n, uint32_t p, const twiddle *table)
{
#if GRAM_AVX2
    if (use_gram_avx2()) {
        inverse_avx2(a, n, p, table);
        return;
    }
#endif
    inverse_scalar(a, n, p, table);
}

static int32_t centered(uint32_t x, uint32_t p)
{
    return (int32_t)x - (int32_t)(x > p / 2) * (int32_t)p;
}

static void eval(uint32_t *out, const int8_t *in, size_t n,
    uint32_t p, const twiddle *table)
{
    for (size_t i = 0; i < n; ++i)
        out[i] = (uint32_t)((int32_t)p + in[i]);
    forward(out, n, p, table);
}
