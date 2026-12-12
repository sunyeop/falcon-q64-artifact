#ifndef FALCON_Q64_CANDIDATE_H
#define FALCON_Q64_CANDIDATE_H

#include "../include/falcon_q64.h"

/* Leaf isigma words and node multipliers of the tree. work holds n words. */
int q64_tree(unsigned n, __int128 *diag, uint8_t *leaf_bytes, uint8_t *node_bytes, __int128 *work);

#endif
