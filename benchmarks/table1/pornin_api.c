#include "fndsa.h"
#include <stdint.h>

#define SHOW __attribute__((visibility("default")))

SHOW size_t pornin_size(unsigned logn) {
    return FNDSA_EXP_KEY_SIZE(logn);
}

SHOW int pornin_expand(void *out, size_t capacity, const void *sk, size_t sk_len,
                       void *scratch, size_t scratch_len) {
    (void)scratch;
    (void)scratch_len;
    return fndsa_expand_signkey(sk, sk_len, out, capacity) ? 0 : 1;
}

SHOW int pornin_check(const void *sk, size_t sk_len, void *out, size_t capacity,
                      const void *pk, size_t pk_len, unsigned logn) {
    uint8_t signature[1280], scratch[40000], seed[40] = {0};
    const uint8_t message[] = "expansion-benchmark";
    void *key = fndsa_expand_signkey(sk, sk_len, out, capacity);
    if (!key) return 0;
    size_t len = fndsa_signexp_seeded_temp(key, NULL, 0, FNDSA_HASH_ID_RAW,
        message, sizeof message, seed, sizeof seed, signature, sizeof signature,
        scratch, sizeof scratch);
    return len == FNDSA_SIGNATURE_SIZE(logn) &&
        fndsa_verify_temp(signature, len, pk, pk_len, NULL, 0, FNDSA_HASH_ID_RAW,
            message, sizeof message, scratch, sizeof scratch);
}
