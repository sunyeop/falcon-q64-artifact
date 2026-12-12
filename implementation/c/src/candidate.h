#ifndef FALCON_Q64_CANDIDATE_H
#define FALCON_Q64_CANDIDATE_H

#include <stddef.h>
#include <stdint.h>

/* All entry points return 1 on success and 0 on failure. The public key is
 * derived from the private key. */
int falcon_prepare_q64(const uint8_t *sk, size_t sk_len, uint8_t *out, size_t out_len);

/* The same expansion with caller-provided working memory and no heap call.
 * falcon_prepare_q64_tmp_size gives the required length for a degree, or 0
 * if unsupported. tmp may have any alignment. It holds secret-dependent
 * values on return. */
size_t falcon_prepare_q64_tmp_size(unsigned logn);
int falcon_prepare_q64_tmp(const uint8_t *sk, size_t sk_len, uint8_t *out, size_t out_len,
    void *tmp, size_t tmp_len);

/* Leaf isigma words and node multipliers of the tree. work holds n words. */
int q64_tree(unsigned n, __int128 *diag, uint8_t *leaf_bytes, uint8_t *node_bytes, __int128 *work);

#endif
