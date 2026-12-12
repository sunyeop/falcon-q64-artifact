#ifndef FALCON_Q64_DIRECT_LEAF_H
#define FALCON_Q64_DIRECT_LEAF_H

#include "sign_inner.h"

/* SamplerZAC leaf. A group stores 320 bytes of independent 20-bit prefixes and
 * seven 8-byte reserve words (376 random bytes). The next 8 bytes are local
 * state, followed by the 128 four-byte cell descriptors of the prefixes,
 * 896 bytes in all. slot is the public pair index, 0 through 63. At the first
 * pair, fill the random bytes, clear the state and call pooled_decode. */
enum {
    FALCON_GROUP_PAIRS = 64,
    FALCON_GROUP_RANDOM_BYTES = 376,
    FALCON_GROUP_CELL_OFFSET = 384,
    FALCON_GROUP_SCRATCH_BYTES = 896
};
void pooled_decode(void *scratch, unsigned logn);
void pooled_draw(uint64_t isigma, const uint64_t mu[2], int32_t out[2],
                 void *scratch, unsigned slot);

#endif
