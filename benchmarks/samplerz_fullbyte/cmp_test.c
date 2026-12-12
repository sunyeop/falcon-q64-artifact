/* Check that the full-width branch-free test returns the same bit as the lazy
 * byte-wise test of Pornin / CRYPTO for the same 8 random bytes. The inputs mix
 * uniform pairs with pairs sharing a random-length prefix, including w == z. */
#include <stdint.h>
#include <stdio.h>

static uint64_t s = 0x243F6A8885A308D3u;
static uint64_t next(void) { s ^= s << 13; s ^= s >> 7; s ^= s << 17; return s; }

static int lazy(const uint8_t b[8], uint64_t z)
{
    for (int i = 56, k = 0; i >= 0; i -= 8, ++k) {
        unsigned w = b[k], bz = (unsigned)(z >> i) & 0xFF;
        if (w != bz) return w < bz;
    }
    return 0;
}

static int full(const uint8_t b[8], uint64_t z)
{
    uint64_t w = 0;
    for (int i = 56, k = 0; i >= 0; i -= 8, ++k) w |= (uint64_t)b[k] << i;
    return (int)((((~w) & z) | ((~(w ^ z)) & (w - z))) >> 63);
}

int main(void)
{
    unsigned long long tests = 0, bad = 0, equal = 0;
    for (unsigned long long t = 0; t < 200000000ull; ++t) {
        uint64_t z = next(), w = next();
        unsigned keep = (unsigned)(t % 9);          /* number of leading bytes shared */
        if (keep) {
            uint64_t mask = keep == 8 ? ~(uint64_t)0 : ~(~(uint64_t)0 >> (8*keep));
            w = (z & mask) | (w & ~mask);
        }
        if (t % 4096 == 0) z >>= next() % 64;       /* small z, as after the 2^-s shift */
        uint8_t b[8];
        for (int k = 0; k < 8; ++k) b[k] = (uint8_t)(w >> (56 - 8*k));
        equal += w == z;
        bad += lazy(b, z) != full(b, z);
        ++tests;
    }
    printf("tests=%llu equal_pairs=%llu mismatches=%llu\n", tests, equal, bad);
    return bad != 0;
}
