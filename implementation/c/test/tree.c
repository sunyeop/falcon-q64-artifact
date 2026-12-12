/* Exercise the private leaf arithmetic on synthetic Q64 diagonals. */
#include <stdio.h>
#include "selected-tree.c"

static int same_pair(q64_tree_config cfg, q64_u128 x, q64_u128 y)
{
    uint8_t a[32] = {0}, b[32] = {0};
    cfg.leaves = a;
    rounded_leaf_isigmas(&cfg, x, 0);
    cfg.leaves = b;
    rounded_leaf_isigmas(&cfg, y, 0);
    return memcmp(a, b, sizeof a) == 0;
}

static int check_leaf(unsigned logn)
{
    const q64_u128 low = (q64_u128)8192 << 64, high = (q64_u128)18432 << 64;
    const q64_u128 step = 1u << 15, half = step / 2;
    /* Use the full word range so final clipping cannot hide a difference
     * at the diagonal endpoints. One rounding step discards 15 bits. */
    q64_tree_config cfg = { .quarter = 1, .scale = falcon_isigma_scale(logn), .hi = UINT64_MAX };
    if (!same_pair(cfg, low - step, low) || !same_pair(cfg, high + step, high)
        || same_pair(cfg, low + step, low) || same_pair(cfg, high - step, high)
        || !same_pair(cfg, low + half - 1, low) || !same_pair(cfg, low + half, low + step)
        || !same_pair(cfg, high - half - 1, high - step) || !same_pair(cfg, high - half, high)) {
        return 0;
    }

    const uint64_t lo = falcon_isigma_min(logn), hi = falcon_isigma_max(logn);
    const uint64_t words[] = {lo - 1, lo, lo + 1, hi - 1, hi, hi + 1};
    for (unsigned i = 0; i < sizeof words / sizeof words[0]; ++i) {
        uint64_t x = words[i];
        if (clipped(x, lo, hi) != (x < lo ? lo : x > hi ? hi : x)) return 0;
    }
    return 1;
}

static int check_diagonal_limits(unsigned logn)
{
    const unsigned n = 1u << logn;
    q64_i128 diag[512], work[1024];
    uint8_t leaves[8 * 1024], nodes[8 * 9 * 256];
    const q64_i128 lo = (q64_i128)FALCON_DIAGONAL_MIN_WORD << 64;
    const q64_i128 hi = (q64_i128)FALCON_DIAGONAL_MAX_WORD << 64;
    const q64_i128 values[] = {lo, lo + 1, hi - 1, hi};
    for (unsigned i = 0; i < 4; ++i) {
        for (unsigned j = 0; j < n / 2; ++j) diag[j] = values[i];
        if (q64_tree(n, diag, leaves, nodes, work) != (i == 1 || i == 2)) return 0;
    }
    return 1;
}

int main(void)
{
    for (unsigned logn = 9; logn <= 10; ++logn) {
        if (!check_leaf(logn) || !check_diagonal_limits(logn)) {
            fprintf(stderr, "tree arithmetic test failed for degree %u\n", 1u << logn);
            return 1;
        }
    }
    return 0;
}
