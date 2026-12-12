#ifndef FALCON_NEWTON_ROOT_H
#define FALCON_NEWTON_ROOT_H

/* The root components B'_c / a' of the key expansion, with Pornin's
 * normalized Newton reciprocal (rx_div_spec, sign_rx.c of c-fn-dsa
 * 10e9c031) shared by the two components of a slot. Words are Q64 (value
 * times 2^64); R(x) = floor(x + 1/2) on the Q64 grid, floor_u is the floor
 * on that grid.
 *
 *   e = bit_length(floor(a')), in [5, 24] for an admitted a' in (16, 2^24);
 *   t = floor_u(a' / 2^e), in [1/2, 1);
 *   x = 48/17 - R(32/17 * t), then five times x <- x + R((1 - R(x t)) x);
 *   component = R(x * floor_u(B'_c / 2^e)).
 *
 * The seed constants are Pornin's RX_32_17 and RX_48_17. The reciprocal
 * 1/a' itself is not formed. No branch or memory address depends on a' or
 * B'_c: e is a count of leading zeros, used only as a shift amount. */

#include "wide.h"
#include "params.h"

/* 1 if a Q64 Gram word lies outside the open admission interval
 * (16, 2^24). */
static inline unsigned hybrid_bad_gram(q64_i128 gram)
{
    const q64_u128 w = (q64_u128)gram;
    const uint64_t offset = (uint64_t)(w >> 64) - FALCON_DIAGONAL_MIN_WORD;
    const uint64_t nonzero_word = offset | (uint64_t)w;
    const uint64_t nonzero = (nonzero_word | (UINT64_C(0) - nonzero_word)) >> 63;
    const q64_u128 upper = (q64_u128)offset - (FALCON_DIAGONAL_MAX_WORD - FALCON_DIAGONAL_MIN_WORD);
    const uint64_t below_upper = (uint64_t)(upper >> 64) & 1;
    unsigned bad = (unsigned)(1 ^ (nonzero & below_upper));
    /* Keep the following secret mask selection as integer arithmetic. */
    __asm__("" : "+r"(bad));
    return bad;
}

typedef struct {
    uint64_t xl, xh;   /* x = xh * 2^64 + xl, about 1/t, in [1, 2 + 2^-60] */
    unsigned e;
} q64_newton_root;

/* The reciprocal x and the shift e of an admitted Gram word a'. */
static inline q64_newton_root newton_root_prepare(q64_u128 denominator)
{
    const q64_u128 half = (q64_u128)1 << 63;
    const uint64_t k32 = UINT64_C(0xE1E1E1E1E1E1E1E2);                    /* 32/17 - 1 */
    const q64_u128 k48 = ((q64_u128)2 << 64) | UINT64_C(0xD2D2D2D2D2D2D2D3); /* 48/17 */
    const unsigned e = 64u - (unsigned)__builtin_clzll((uint64_t)(denominator >> 64));
    const uint64_t t = (uint64_t)(denominator >> e);
    /* R(32/17 t) = t + R((32/17 - 1) t): t * 2^64 is on the grid. */
    q64_u128 x = k48 - ((q64_u128)t + (uint64_t)(((q64_u128)k32 * t + half) >> 64));
    for (unsigned i = 0; i < 5; ++i) {
        const uint64_t xl = (uint64_t)x, xh = (uint64_t)(x >> 64);
        /* R(x t): xh * t * 2^64 is on the grid. */
        const q64_u128 y = (q64_u128)xh * t + (uint64_t)(((q64_u128)xl * t + half) >> 64);
        /* 1 - R(x t), below 2^-4 in magnitude, as a signed Q64 word. */
        const int64_t d = (int64_t)(UINT64_C(0) - (uint64_t)y);
        /* R(d x) = floor((d xl + 2^63) / 2^64) + d xh, with d xl formed as
         * the unsigned product minus xl * 2^64 for a negative d. */
        const uint64_t neg = (uint64_t)(d >> 63);
        const q64_i128 p = (q64_i128)((q64_u128)(uint64_t)d * xl - ((q64_u128)(xl & neg) << 64));
        x += (q64_u128)(((p + (q64_i128)half) >> 64) + (q64_i128)d * (q64_i128)xh);
    }
    return (q64_newton_root){(uint64_t)x, (uint64_t)(x >> 64), e};
}

/* R(x * floor_u(B'_c / 2^e)). With w = wh * 2^64 + wl (wh signed), the
 * product w xl is wh xl 2^64 + wl xl and only wl xl has rounding bits. */
static inline q64_i128 newton_round_root(q64_i128 cross, const q64_newton_root *r)
{
    const q64_u128 half = (q64_u128)1 << 63;
    const q64_i128 w = cross >> r->e;
    const uint64_t wl = (uint64_t)w;
    const int64_t wh = (int64_t)(w >> 64);
    const uint64_t neg = (uint64_t)(wh >> 63);
    const q64_i128 mid = (q64_i128)((q64_u128)(uint64_t)wh * r->xl - ((q64_u128)(r->xl & neg) << 64));
    const uint64_t low = (uint64_t)(((q64_u128)wl * r->xl + half) >> 64);
    return mid + (q64_i128)low + w * (q64_i128)r->xh;
}

#endif
