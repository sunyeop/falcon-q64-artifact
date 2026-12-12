#ifndef FALCON_Q64_WIDE_H
#define FALCON_Q64_WIDE_H

#include <stdint.h>

typedef __int128 q64_i128;
typedef unsigned __int128 q64_u128;

static inline q64_u128 q64_abs128(q64_i128 x)
{
    q64_u128 v = (q64_u128)x;
    q64_u128 sign = v >> 127;
    return (v ^ (0 - sign)) + sign;
}

/* Every value that approximates a real number rounds once to nearest with
 * ties up, R(x) = floor(x + 1/2). Given the comparison of the discarded
 * fraction with one half (above, tie), return the increment. A value held
 * as its floor (negative = 0) rounds up at a tie. A magnitude that is
 * negated afterwards (negative = 1) rounds down at a tie, so that the
 * signed result is again floor(x + 1/2). */
static inline unsigned q64_round_up(unsigned above, unsigned tie, unsigned negative)
{
    return above | (tie & (negative ^ 1u));
}

/* R((head*2^64 + low) / 2^(64+shift)) for 0 < shift < 64. */
static inline q64_u128 q64_rounded_shift(q64_u128 head, uint64_t low, unsigned shift)
{
    const uint64_t fraction = (uint64_t)head & ((UINT64_C(1) << shift) - 1);
    const uint64_t half = UINT64_C(1) << (shift - 1);
    const unsigned above = (fraction > half) | ((fraction == half) & (low != 0));
    const unsigned tie = (fraction == half) & (low == 0);
    return (head >> shift) + q64_round_up(above, tie, 0);
}

/* R(x*t/2^64) for an unsigned two-limb x. */
static inline q64_u128 q64_rounded_product(q64_u128 x, uint64_t t)
{
    const q64_u128 lo = (q64_u128)(uint64_t)x * t;
    const q64_u128 head = (x >> 64) * t + (lo >> 64);
    const uint64_t rem = (uint64_t)lo, half = UINT64_C(1) << 63;
    return head + q64_round_up(rem > half, rem == half, 0);
}

#endif
