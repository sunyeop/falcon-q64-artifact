/* Feed pairs of draws to the signing traversal in sign_direct.c. */
#include "direct_leaf.h"

static inline void
next_pair_from_stream(uint64_t isigma, const uint64_t mu[2], shake_context *stream,
                      int32_t out[2], void *scratch, unsigned position, unsigned logn)
{
    /* The walk counts down from n/2-1, so each walk starts at slot zero. */
    unsigned slot = (FALCON_GROUP_PAIRS - 1) - (position % FALCON_GROUP_PAIRS);
    uint8_t *bytes = scratch;
    if (slot == 0) {
        shake_extract(stream, bytes, FALCON_GROUP_RANDOM_BYTES);
#ifndef FALCON_INDEPENDENT80
        memset(bytes + FALCON_GROUP_RANDOM_BYTES, 0,
               FALCON_GROUP_CELL_OFFSET - FALCON_GROUP_RANDOM_BYTES);
#endif
        q64_decode_block(scratch, logn);
    }
    q64_draw_pair(isigma, mu, out, scratch, slot);
}

/* At the common leaf call, pos is the public traversal position and
 * k->logn the public degree. The group uses FALCON_GROUP_SCRATCH_BYTES (896)
 * of scratch. On the right walk, scratch is the unused z0 (at least 1024
 * bytes). During each child of the left root it is the unused first half of
 * tree (at least 3072 bytes). Each child ends after n/4 pairs, so its final
 * group finishes before the root overwrites the shared storage. */
_Static_assert(512 / 4 % FALCON_GROUP_PAIRS == 0, "incomplete group at a subtree boundary");
_Static_assert(FALCON_GROUP_SCRATCH_BYTES <= 1024, "SamplerZAC exceeds the right walk scratch");
#include "sign_direct.c"
