#ifndef FALCON_Q64_H
#define FALCON_Q64_H
#include <stddef.h>
#include <stdint.h>

/* Key expansion and signing with 64 fractional bits.
 *
 * An encoded FN-DSA signing key is expanded once into a byte string; the
 * verifying key h = g/f mod q is derived from it and the hash of the verifying
 * key is copied from the signing key. A signing context borrows that byte
 * string and signs any number of messages. Signatures use the padded
 * raw-message format verified by Pornin's fixed-point FN-DSA implementation
 * at revision 10e9c031.
 *
 * The build selects SamplerZAC with a shared reserve (default) or independent
 * 80-bit inputs (make SAMPLER=independent80). Both accept the same expanded
 * keys. Given the same signing inputs, the two builds generally produce
 * different signatures.
 *
 * Expanded-key length in bytes for degree n = 2^logn:
 *   105 + 14*n + 8*(n + (logn-1)*n/4),
 * where 14*n covers h, f and F (4*n) and the root components, a signed
 * Q16.64 cell of 10 bytes each (10*n). The first byte is 0x70 + logn.
 *
 * All buffers in one call must be pairwise disjoint, including the
 * borrowed expanded key. Overlap is unchecked and gives undefined results.
 * The caller and other threads must leave the buffers untouched until
 * the call returns. Expansion writes out while it still reads sk. Signing
 * writes each attempt's salt into sig and clears the used part of tmp
 * after the final attempt.
 */

/* Serialized key length in bytes, or 0 unless logn is 9 or 10. */
size_t falcon_expanded_key_size(unsigned logn);

/* Both expansion functions return 1 on success and 0 on failure. out_len
 * is the buffer capacity and must be at least falcon_expanded_key_size(logn).
 * Rejected arguments leave out untouched. A later failure, including a
 * failed allocation, clears the expanded-key bytes. Neither function writes
 * beyond this length. falcon_prepare_q64 clears its heap temporaries before
 * freeing them. */
int falcon_prepare_q64(const uint8_t *sk, size_t sk_len, uint8_t *out, size_t out_len);

/* The same expansion with caller-provided working memory and no heap call.
 * falcon_prepare_q64_tmp_size returns 92*2^logn + 16 bytes, or 0 for an
 * unsupported degree. tmp_len must be at least this length. tmp may have
 * any alignment and holds secret-dependent values on return. */
size_t falcon_prepare_q64_tmp_size(unsigned logn);
int falcon_prepare_q64_tmp(const uint8_t *sk, size_t sk_len, uint8_t *out, size_t out_len,
                           void *tmp, size_t tmp_len);

typedef struct falcon_signing_key falcon_signing_key;

/* len must equal falcon_expanded_key_size(logn), even if the buffer has
 * spare capacity. The constructor returns NULL if opening the key fails.
 * Keep the expanded key valid and unchanged until falcon_signing_key_free. */
falcon_signing_key *falcon_signing_key_new(const uint8_t *expanded, size_t len);
void falcon_signing_key_free(falcon_signing_key *key);

/* All signing functions require 40 fresh random bytes per call. ctx_len
 * may be at most 255 bytes. ctx and msg may be NULL only when their
 * respective lengths are zero. sig_len is the capacity, at least 666 bytes
 * for degree 512 or 1280 for degree 1024. The functions return the signature
 * length on success and 0 on failure. Rejected arguments leave sig untouched.
 * Failure after signing starts clears the signature bytes. Bytes beyond the
 * signature length are never written.
 *
 * falcon_sign_tmp makes no heap calls. tmp_len must be at least
 * falcon_sign_tmp_size(logn) = 34*2^logn + 31 bytes (0 for an unsupported
 * degree). tmp may have any alignment. The signer aligns it to 32 bytes
 * and clears the part it used before returning. */
size_t falcon_sign_tmp_size(unsigned logn);
size_t falcon_sign_tmp(const falcon_signing_key *key, const void *ctx, size_t ctx_len, const void *msg,
                       size_t msg_len, const uint8_t entropy[40], uint8_t *sig, size_t sig_len,
                       void *tmp, size_t tmp_len);

/* falcon_sign_tmp with working memory from malloc. Returns zero, without
 * writing sig, if the allocation fails. */
size_t falcon_sign(const falcon_signing_key *key, const void *ctx, size_t ctx_len, const void *msg, size_t msg_len,
                   const uint8_t entropy[40], uint8_t *sig, size_t sig_len);

/* Opens the expanded key, signs and closes it. len is the exact serialized
 * key length. Failure to open the key or allocate workspace leaves sig untouched. */
size_t falcon_sign_prepared(const uint8_t *expanded, size_t len, const void *ctx, size_t ctx_len, const void *msg,
                            size_t msg_len, const uint8_t entropy[40], uint8_t *sig, size_t sig_len);
#endif
