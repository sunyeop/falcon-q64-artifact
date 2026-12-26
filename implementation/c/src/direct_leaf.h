#ifndef FALCON_Q64_DIRECT_LEAF_H
#define FALCON_Q64_DIRECT_LEAF_H

#include "sign_inner.h"

/* Each group starts with the prefixes and then the 64-bit low words, in
 * little-endian order. The last part holds one 32-bit descriptor per draw.
 * The public pair index slot is in [0, FALCON_GROUP_PAIRS). */
enum {
#ifdef FALCON_INDEPENDENT80
    /* Draw i uses prefix i and low word i. */
    FALCON_PREFIX_BITS = 16,
    FALCON_GROUP_PAIRS = 32,
    FALCON_GROUP_RANDOM_BYTES = 640,
    FALCON_GROUP_CELL_OFFSET = 640,
#else
    /* A block of 128 prefixes shares seven low words. The next eight
     * bytes hold the reserve counter and padding. */
    FALCON_PREFIX_BITS = 20,
    FALCON_GROUP_PAIRS = 64,
    FALCON_GROUP_RANDOM_BYTES = 376,
    FALCON_GROUP_CELL_OFFSET = 384,
#endif
    FALCON_GROUP_DRAWS = 2 * FALCON_GROUP_PAIRS,
    FALCON_GROUP_PREFIX_BYTES = FALCON_GROUP_DRAWS * FALCON_PREFIX_BITS / 8,
    FALCON_GROUP_SCRATCH_BYTES = 896
};
_Static_assert(FALCON_GROUP_CELL_OFFSET + 4 * FALCON_GROUP_DRAWS ==
               FALCON_GROUP_SCRATCH_BYTES, "SamplerZAC scratch layout");
void q64_decode_block(void *scratch, unsigned logn);
void q64_draw_pair(uint64_t isigma, const uint64_t mu[2], int32_t out[2],
                   void *scratch, unsigned slot);

#endif
