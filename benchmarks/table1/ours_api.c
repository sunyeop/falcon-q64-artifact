#include "falcon_q64.h"

#define SHOW __attribute__((visibility("default")))

SHOW size_t ours_scratch(unsigned logn)
{
    return falcon_prepare_q64_tmp_size(logn);
}

SHOW int ours_expand(const uint8_t *sk, size_t sk_len, uint8_t *out, size_t out_len,
                     void *scratch, size_t scratch_len)
{
    return falcon_prepare_q64_tmp(sk, sk_len, out, out_len, scratch, scratch_len);
}

SHOW falcon_signing_key *ours_open(const uint8_t *expanded, size_t len)
{
    return falcon_signing_key_new(expanded, len);
}

SHOW void ours_close(falcon_signing_key *key)
{
    falcon_signing_key_free(key);
}
