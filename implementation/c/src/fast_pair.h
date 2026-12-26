/* Q35 seed. With v = d/2^63 in [1,2), its first approximation r of 1/v is
 * the affine function 24/17 - (8/17)v, half the value of the public
 * fixed-point approximation 48/17 - (32/17)b at b = v/2. It reads no
 * table and satisfies |1 - v*r| < 1/17 + 3/2^21 < 121/2048, which is all
 * the series below uses. */
static inline uint64_t short_tree_seed(uint64_t d)
{
    enum { SEED_BITS = 21 };
    uint64_t r = UINT64_C(2960685) - (((d >> 42) * UINT64_C(986895)) >> 21);
    uint64_t x = d >> 28;
    int64_t e = (INT64_C(1) << 35) - (int64_t)((x * r) >> SEED_BITS);
    int64_t e2 = (e * e) >> 35;
    int64_t e3 = (e * e2) >> 35;
    int64_t e4 = (e2 * e2) >> 35;
    int64_t first = e + e2 + e3;
    int64_t corr = first + e4 + ((first * e4) >> 35);
    return (r * ((uint64_t)((INT64_C(1) << 35) + corr))) << (28 - SEED_BITS);
}

/* One Newton step from the seed. Subtracting one extra unit through ~product
 * makes the result a lower estimate of floor(2^126/d); the seed bound gives
 * a deficit strictly below 3. */
static inline uint64_t short_tree_newton(uint64_t d)
{
    const uint64_t seed = short_tree_seed(d);
    const uint64_t product = (uint64_t)(((q64_u128)d * seed) >> 63);
    return (uint64_t)(((q64_u128)seed * ~product) >> 63);
}
