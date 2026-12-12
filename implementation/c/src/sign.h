#ifndef FALCON_C_SIGN_H
#define FALCON_C_SIGN_H
#include <stddef.h>
#include <stdint.h>

typedef struct falcon_signing_key falcon_signing_key;

/* The expanded key must stay valid and must not be modified until
 * falcon_signing_key_free. */
falcon_signing_key *falcon_signing_key_new(const uint8_t *payload, size_t len);
void falcon_signing_key_free(falcon_signing_key *key);
/* See include/falcon_q64.h. */
size_t falcon_sign_tmp_size(unsigned logn);
size_t falcon_sign_tmp(const falcon_signing_key *key, const void *ctx, size_t ctx_len,
                       const void *msg, size_t msg_len, const uint8_t entropy[40],
                       uint8_t *sig, size_t sig_len, void *tmp, size_t tmp_len);
size_t falcon_sign(const falcon_signing_key *key, const void *ctx, size_t ctx_len,
                   const void *msg, size_t msg_len, const uint8_t entropy[40],
                   uint8_t *sig, size_t sig_len);
size_t falcon_sign_prepared(const uint8_t *payload, size_t len,
                            const void *ctx, size_t ctx_len, const void *msg,
                            size_t msg_len, const uint8_t entropy[40],
                            uint8_t *sig, size_t sig_len);
#endif
