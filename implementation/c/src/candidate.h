#ifndef FALCON_Q64_CANDIDATE_H
#define FALCON_Q64_CANDIDATE_H

#include "../include/falcon_q64.h"

/* The spectrum uses 3n words. Its Gram input occupies part of that space. */
int32_t *q64_gram_input(unsigned n, __int128 *workspace);
int q64_hybrid_spectrum(unsigned n, const int32_t *gram, const int32_t *cross,
                        __int128 *diag, __int128 *root, __int128 *workspace);

/* Leaf isigma words and node multipliers of the tree. work holds n words. */
int q64_tree(unsigned n, __int128 *diag, uint8_t *leaf_bytes, uint8_t *node_bytes, __int128 *work);

#endif
