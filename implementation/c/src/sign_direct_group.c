/* The signing unit: sign_direct.c with falcon_direct_pair defined over the
 * SamplerZAC group routines pooled_decode and pooled_draw. */
#include "direct_leaf.h"

static inline void
draw_group_pair(uint64_t isigma, const uint64_t mu[2], shake_context *stream,
                int32_t out[2], void *scratch, unsigned position, unsigned logn)
{
    /* The walk counts down from n/2-1, so each walk starts at slot zero. */
    unsigned slot = (FALCON_GROUP_PAIRS - 1) - (position % FALCON_GROUP_PAIRS);
    uint8_t *bytes = scratch;
    if (slot == 0) {
        shake_extract(stream, bytes, FALCON_GROUP_RANDOM_BYTES);
        memset(bytes + FALCON_GROUP_RANDOM_BYTES, 0,
               FALCON_GROUP_CELL_OFFSET - FALCON_GROUP_RANDOM_BYTES);
        pooled_decode(scratch, logn);
    }
    pooled_draw(isigma, mu, out, scratch, slot);
}

/* At the common leaf call, pos is the public traversal position and
 * k->logn the public degree. The group uses FALCON_GROUP_SCRATCH_BYTES (896)
 * of scratch. On the right walk, scratch is the unused z0 (at least 1024
 * bytes). During each child of the left root it is the unused first half of
 * tree (at least 3072 bytes). Each child ends after n/4 pairs, a multiple of
 * 64; its final group finishes before the root overwrites the shared
 * storage. */
#define falcon_direct_pair(isigma, mu, stream, out, scratch) \
    draw_group_pair(isigma, mu, stream, out, scratch, pos, k->logn)
#include "sign_direct.c"
