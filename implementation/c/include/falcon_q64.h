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
 * Buffers: no buffer passed to a call may overlap another buffer of the
 * same call, and none may be read or modified by the caller or another
 * thread before the call returns. Overlap is not detected; the result is
 * then undefined. The cases that break: the expansion writes into out
 * before it has read all of sk, and into tmp while it reads sk and writes
 * out; the signer writes the salt of each attempt into sig while it still
 * reads the expanded key, msg, ctx and entropy, and clears tmp after the
 * signature is complete. Before a call returns, out and sig hold
 * intermediate values (for example the salts of rejected attempts).
 */

/* All expansion entry points return 1 on success and 0 on failure. The
 * expanded key is written directly into out, a buffer separate from sk
 * (see Buffers above); if the arguments are rejected, out is not written,
 * and if anything fails after that, including an allocation, the first
 * expanded-key-length bytes of out are cleared. falcon_prepare_q64 clears
 * its heap temporaries before freeing them. */
int falcon_prepare_q64(const uint8_t *sk, size_t sk_len, uint8_t *out, size_t out_len);

/* The same expansion with caller-provided working memory and no heap call.
 * falcon_prepare_q64_tmp_size gives the required length, or 0 if the degree
 * is unsupported. tmp may have any alignment, must not overlap sk or out,
 * and holds secret-dependent values on return. */
size_t falcon_prepare_q64_tmp_size(unsigned logn);
int falcon_prepare_q64_tmp(const uint8_t *sk, size_t sk_len, uint8_t *out, size_t out_len,
                           void *tmp, size_t tmp_len);

typedef struct falcon_signing_key falcon_signing_key;

/* The expanded key must stay valid and must not be modified until
 * falcon_signing_key_free; it is read by every signing call, so it must not
 * overlap the sig or tmp buffer of any of them. */
falcon_signing_key *falcon_signing_key_new(const uint8_t *expanded, size_t len);
void falcon_signing_key_free(falcon_signing_key *key);

/* Signing with caller-provided working memory and no heap call. The caller
 * supplies 40 fresh random bytes for each call. tmp_len must be at least
 * falcon_sign_tmp_size(logn) = 34*2^logn + 31 bytes (0 for an unsupported
 * degree); tmp may have any alignment, the signer aligns it to 32 bytes and
 * clears the part it used before returning. sig_len is the buffer capacity,
 * at least 666 for degree 512 or 1280 for degree 1024; the signature is
 * written directly into sig. sig, tmp, the expanded key, msg, ctx and
 * entropy must be pairwise disjoint (see Buffers above): a sig inside tmp
 * would be erased with tmp. Returns the signature length, or zero on failure. If the
 * arguments are rejected, sig is not written; if signing fails after that,
 * the first 666 or 1280 bytes of sig are cleared. Bytes beyond the signature
 * length are never written. */
size_t falcon_sign_tmp_size(unsigned logn);
size_t falcon_sign_tmp(const falcon_signing_key *key, const void *ctx, size_t ctx_len, const void *msg,
                       size_t msg_len, const uint8_t entropy[40], uint8_t *sig, size_t sig_len,
                       void *tmp, size_t tmp_len);

/* falcon_sign_tmp with working memory from malloc. Returns zero, without
 * writing sig, if the allocation fails. */
size_t falcon_sign(const falcon_signing_key *key, const void *ctx, size_t ctx_len, const void *msg, size_t msg_len,
                   const uint8_t entropy[40], uint8_t *sig, size_t sig_len);

/* Opens the expanded key, signs and closes it. */
size_t falcon_sign_prepared(const uint8_t *expanded, size_t len, const void *ctx, size_t ctx_len, const void *msg,
                            size_t msg_len, const uint8_t entropy[40], uint8_t *sig, size_t sig_len);
#endif
