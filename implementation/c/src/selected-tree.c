#include <string.h>
#include <stddef.h>

#include "candidate.h"
#include "tables.h"
#include "wide.h"
#include "fast_pair.h"
#include "params.h"

typedef struct {
    unsigned quarter;
    uint64_t scale, lo, hi;
    uint8_t *leaves;
    uint8_t *nodes;
} q64_tree_config;

/* Store the low 64 bits of a word, little-endian. */
static inline void q64_put_word(uint8_t *dst, q64_u128 value)
{
#if __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
    uint64_t lo = (uint64_t)value;
    memcpy(dst, &lo, sizeof lo);
#else
    for (unsigned i = 0; i < 8; ++i) {
        dst[i] = (uint8_t)value;
        value >>= 8;
    }
#endif
}

/* floor(4zn/2^128) for 2^63 <= d < 2^64 and n < d*2^64, where z is the
 * uncorrected Newton estimate of 2^126/d (0 <= 2^128/d - 4z < 12). The
 * result never exceeds floor(n/d) and is below n/d by less than
 * 1 + 12n/(2^64 d). */
static inline uint64_t normalized_quotient(q64_u128 n, uint64_t d)
{
    const uint64_t z = short_tree_newton(d), hi = (uint64_t)(n >> 64), lo = (uint64_t)n;
    const q64_u128 t = (q64_u128)z * hi + (((q64_u128)z * lo) >> 64);
    return (uint64_t)(t >> 62);
}

/* Make the materialized mask opaque so the compiler preserves a select
 * on both limbs instead of introducing control flow on the comparison. */
static inline q64_u128 q64_tree_mask(unsigned bit)
{
    uint64_t mask = UINT64_C(0) - bit;
#if defined(__GNUC__) || defined(__clang__)
    __asm__ volatile ("" : "+r"(mask));
#else
    volatile uint64_t stored = mask;
    mask = stored;
#endif
    return ((q64_u128)mask << 64) | mask;
}

/* The children and the node multiplier of a tree node, from a normalized
 * quotient. The multiplier is stored with 63 fractional bits. */
static inline void rounded_pair(q64_u128 x,q64_u128 y,q64_i128 proj,
                                q64_i128 *left,q64_i128 *right,q64_i128 *node)
{
    q64_u128 s=x+y, bits=q64_tree_mask(x<y);
    q64_u128 smaller=y^((x^y)&bits);
    q64_u128 delta=s-2*smaller;
    /* The leading limb is positive for every admitted input and its children. */
    unsigned k=(unsigned)__builtin_clzll((uint64_t)(s>>64)|1);
    uint64_t d=(uint64_t)((s<<k)>>64);
    q64_u128 a=delta<<k;
    uint64_t ratio=normalized_quotient(a,d);
    /* Halving an integer word rounds down, as in the signer. */
    *left=(q64_i128)(s>>1);
    *right=(q64_i128)(smaller+q64_rounded_product(smaller,ratio));

    /* |proj| <= 1. Every word of the phase table q64_pr is below 2^64 in absolute value. */
    q64_u128 p=q64_abs128(proj)*ratio;
    q64_u128 magnitude=p>>65;
    q64_u128 half=(q64_u128)1<<64;
    q64_u128 rem=p&((half<<1)-1);
    q64_u128 sign=bits ^ ((q64_u128)0-(proj<0));
    /* R of the signed multiplier: a tie rounds the magnitude down if negative. */
    magnitude+=q64_round_up(rem>half, rem==half, (unsigned)(sign&1));
    *node=(q64_i128)((magnitude^sign)-sign);
}

static inline uint64_t clipped(q64_u128 x, uint64_t lo, uint64_t hi)
{
    x ^= (x^lo)&q64_tree_mask(x<lo);
    x ^= (x^hi)&q64_tree_mask(x>hi);
    return (uint64_t)x;
}

/* Both reciprocal standard deviations (isigma words) of a leaf pair from a bounded
 * Q64 inverse-square-root estimate. */
static inline void rounded_leaf_isigmas(const q64_tree_config *cfg,q64_u128 x,unsigned path)
{
    const q64_u128 B=(q64_u128)1<<64;
    const q64_u128 low=8192*B, high=18432*B;
    x ^= (x^low)&q64_tree_mask(x<low);
    x ^= (x^high)&q64_tree_mask(x>high);
    uint64_t v=(uint64_t)(x>>15), rem=(uint64_t)x&32767;
    v+=q64_round_up(rem>16384, rem==16384, 0);
    uint64_t t=(UINT64_C(7)<<61)-(uint64_t)(((q64_u128)3*v)>>2);
    for (unsigned stage=0;stage<4;stage++) {
        uint64_t sq=(uint64_t)(((q64_u128)t*t)>>64);
        uint64_t z=(uint64_t)(((q64_u128)v*sq)>>64);
        int64_t e=(int64_t)((UINT64_C(1)<<61)-z);
        t+=(uint64_t)(((q64_i128)t*e)>>62);
    }
    /* Each word is a rounding of an exact product with t:
     * direct = R(scale*v*t/2^119) and mirror = R(q*scale*t/2^70). */
    q64_u128 c=(q64_u128)cfg->scale*v;
    q64_u128 p=(q64_u128)(uint64_t)c*t;
    q64_u128 a=q64_rounded_shift((c>>64)*t+(p>>64),(uint64_t)p,55);
    c=(q64_u128)FALCON_Q*cfg->scale;
    p=(q64_u128)(uint64_t)c*t;
    q64_u128 b=q64_rounded_shift((c>>64)*t+(p>>64),(uint64_t)p,6);
    q64_put_word(cfg->leaves+(size_t)path*8,clipped(a,cfg->lo,cfg->hi));
    q64_put_word(cfg->leaves+(size_t)(4*cfg->quarter-1-path)*8,clipped(b,cfg->lo,cfg->hi));
}

static void q64_descend(const q64_tree_config *cfg, const q64_i128 *vals,
                        unsigned len, unsigned path, unsigned depth, q64_i128 *work)
{
    if (len == 1) {
        rounded_leaf_isigmas(cfg, (q64_u128)vals[0], path);
        return;
    }

    unsigned half = len / 2;
    q64_i128 *left = work, *right = work + half;
    unsigned offset = depth * cfg->quarter + path * half;
    for (unsigned j = 0; j < half; ++j) {
        q64_u128 x = (q64_u128)vals[2 * j], y = (q64_u128)vals[2 * j + 1];
        q64_i128 gamma;
        rounded_pair(x,y,q64_pr[half+j],&left[j],&right[j],&gamma);
        q64_put_word(cfg->nodes + (size_t)8 * (offset + j), (q64_u128)gamma);
    }

    /* The children share their scratch. Across a path the sizes sum to n-1. */
    q64_descend(cfg, left, half, 2 * path, depth + 1, work + len);
    q64_descend(cfg, right, half, 2 * path + 1, depth + 1, work + len);
}

/* Returns 1 on success. diag has n/2 words and work has at least n. */
int q64_tree(unsigned n, q64_i128 *diag, uint8_t *leaf_bytes,
             uint8_t *node_bytes, q64_i128 *work)
{
    if (n != 512 && n != 1024) {
        return 0;
    }

    unsigned bad = 0;
    for (unsigned j = 0; j < n / 2; ++j) {
        q64_u128 x = (q64_u128)diag[j];
        bad |= (x <= ((q64_u128)FALCON_DIAGONAL_MIN_WORD << 64))
             | (x >= ((q64_u128)FALCON_DIAGONAL_MAX_WORD << 64));
    }
    if (bad) {
        return 0;
    }

    const unsigned logn = n == 512 ? 9 : 10;
    q64_tree_config cfg = {
        .quarter = n / 4,
        .scale = falcon_isigma_scale(logn), .lo = falcon_isigma_min(logn), .hi = falcon_isigma_max(logn),
        .leaves = leaf_bytes, .nodes = node_bytes,
    };
    q64_descend(&cfg, diag, n / 2, 0, 0, work);
    return 1;
}
