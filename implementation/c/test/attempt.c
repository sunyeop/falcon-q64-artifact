/* Unit test of the checked attempt index. The signer source is included so
 * that the test can start at a chosen attempt and evaluate an attempt alone.
 * For Falcon-512 key 0 it searches messages whose attempt 2^64-2 or 2^64-1
 * is accepted or rejected, and checks:
 *   - accepted at 2^64-2: signing from 2^64-2 succeeds with that salt;
 *   - rejected at 2^64-2: signing from 2^64-2 fails (attempt 2^64-1 fails);
 *   - accepted or rejected at 2^64-1: signing from 2^64-1 fails, and the
 *     signature buffer is cleared (no wrap to attempt 0).
 * For key 0 of both degrees and the 32 residues of the workspace address
 * modulo 32, after a successful call and after a call that fails once an
 * attempt has run, it checks that the 34n used bytes of the workspace are
 * zero, that the other bytes of the workspace and the bytes around it keep
 * their fill pattern, and that the bytes after the signature are not
 * written. Usage: attempt KEYS_DIRECTORY */
#include <stdio.h>
#include "sign_direct_group.c"
#include "falcon_q64.h"

static size_t load_degree(const char *dir, unsigned n, const char *kind, uint8_t *buf, size_t cap)
{
    char path[4096];
    snprintf(path, sizeof path, "%s/case_%u_00/%s_%u.bin", dir, n, kind, n);
    FILE *f = fopen(path, "rb");
    if (!f) { fprintf(stderr, "cannot open %s\n", path); exit(2); }
    size_t len = fread(buf, 1, cap, f);
    fclose(f);
    return len;
}

static const uint8_t entropy[40] = "attempt-index test entropy, 40 bytes...";

/* Result of attempt `attempt` for message counter m: 1 accepted, 0 rejected,
 * -1 center out of range. salt receives the salt. */
static int attempt_result(const falcon_signing_key *k, uint32_t m, uint64_t attempt, uint8_t salt[40])
{
    size_t n = (size_t)1 << k->logn;
    uint8_t msg[4] = {(uint8_t)m, (uint8_t)(m >> 8), (uint8_t)(m >> 16), (uint8_t)(m >> 24)};
    uint8_t mu[64], seed[40];
    shake_context stream;
    if (!fndsa_compute_mu(mu, k->hashes, NULL, 0, FNDSA_HASH_ID_RAW, msg, sizeof msg)) exit(3);
    derive_hedged_seed(&stream, seed, k, mu, entropy);
    rx *tree = malloc(n * (2 * sizeof(rx) + 5 * sizeof(uint16_t)));
    if (!tree) exit(3);
    struct sign_work w = {tree, NULL, NULL, NULL, NULL, NULL};
    w.z0 = (uint16_t *)(tree + 2*n); w.z1 = w.z0 + n;
    w.target = w.z1 + n; w.c0 = w.target + n; w.c1 = w.c0 + n;
    int r = sign_attempt(k, seed, mu, attempt, salt, &stream, &w);
    free(tree);
    return r;
}

static size_t sign_message(const falcon_signing_key *k, uint32_t m, uint64_t first, uint8_t *sig, size_t len)
{
    uint8_t msg[4] = {(uint8_t)m, (uint8_t)(m >> 8), (uint8_t)(m >> 16), (uint8_t)(m >> 24)};
    size_t tmp_len = falcon_sign_tmp_size(k->logn);
    void *tmp = malloc(tmp_len);
    if (!tmp) exit(3);
    size_t r = sign_from(k, NULL, 0, msg, sizeof msg, entropy, sig, len, first, tmp, tmp_len);
    free(tmp);
    return r;
}

static int all_zero(const uint8_t *p, size_t len)
{
    uint8_t acc = 0;
    for (size_t i = 0; i < len; i++) acc |= p[i];
    return acc == 0;
}

static size_t load(const char *dir, const char *kind, uint8_t *buf, size_t cap)
{
    return load_degree(dir, 512, kind, buf, cap);
}

/* Workspace contract of falcon_sign_tmp at every alignment, both degrees. */
static int check_workspace(const char *dir)
{
    enum { AROUND = 64, SUFFIX = 16 };
    for (unsigned logn = 9; logn <= 10; logn++) {
        const unsigned n = 1u << logn;
        static uint8_t sk[4096];
        const size_t sk_len = load_degree(dir, n, "key", sk, sizeof sk);
        const size_t key_len = falcon_expanded_key_size(logn);
        uint8_t *expanded = malloc(key_len);
        if (!expanded || falcon_prepare_q64(sk, sk_len, expanded, key_len) != 1) return 0;
        falcon_signing_key *k = falcon_signing_key_new(expanded, key_len);
        if (!k) return 0;
        const size_t outlen = FNDSA_SIGNATURE_SIZE(logn), used_len = (size_t)34 << logn;
        const size_t tmp_len = falcon_sign_tmp_size(logn), big_len = AROUND + 32 + tmp_len + AROUND;
        const uint8_t msg[4] = {1, 2, 3, 4};
        uint8_t *ref = malloc(outlen), *sig = malloc(outlen + SUFFIX), *big = malloc(big_len);
        if (!ref || !sig || !big) return 0;
        if (falcon_sign(k, NULL, 0, msg, 4, entropy, ref, outlen) != outlen) return 0;
        uint8_t *base = (uint8_t *)(((uintptr_t)big + AROUND + 31) & ~(uintptr_t)31);
        for (unsigned failing = 0; failing <= 1; failing++) {
            for (unsigned r = 0; r < 32; r++) {
                uint8_t *tmp = base + r;
                const uint8_t *used = (const uint8_t *)(((uintptr_t)tmp + 31) & ~(uintptr_t)31);
                memset(big, 0xa5, big_len);
                memset(sig, 0x5a, outlen + SUFFIX);
                /* Attempt 2^64-1 runs and then fails, whatever its result. */
                const size_t got = sign_from(k, NULL, 0, msg, 4, entropy, sig, outlen + SUFFIX,
                                             failing ? UINT64_MAX : 0, tmp, tmp_len);
                int ok = failing ? got == 0 && all_zero(sig, outlen)
                                 : got == outlen && !memcmp(sig, ref, outlen);
                for (size_t i = outlen; i < outlen + SUFFIX; i++) ok &= sig[i] == 0x5a;
                for (size_t i = 0; i < big_len; i++) {
                    const int inside = big + i >= used && big + i < used + used_len;
                    ok &= inside ? big[i] == 0 : big[i] == 0xa5;
                }
                if (!ok) {
                    fprintf(stderr, "n=%u residue %u (%s): workspace or output contract broken\n",
                            n, r, failing ? "failing call" : "successful call");
                    return 0;
                }
            }
        }
        printf("n=%u: 32 workspace residues x {successful, failing} call: used %zu bytes zero, "
               "padding, surroundings and output suffix untouched\n", n, used_len);
        free(ref); free(sig); free(big);
        falcon_signing_key_free(k);
        free(expanded);
    }
    return 1;
}

/* First message counter whose attempt `attempt` has result `want`. */
static uint32_t find_message_for_attempt_result(const falcon_signing_key *k, uint64_t attempt, int want)
{
    uint8_t salt[40];
    for (uint32_t m = 0; m < 200000; m++)
        if (attempt_result(k, m, attempt, salt) == want) return m;
    fprintf(stderr, "no message found\n");
    exit(4);
}

/* Attempt labels in unsigned LEB128, and the salts of attempts 127 and 128
 * (one- and two-byte labels) computed directly from the hedged seed. */
static int check_labels(const falcon_signing_key *k)
{
    static const struct { uint64_t attempt; size_t len; uint8_t bytes[10]; } cases[] = {
        {0, 1, {0}}, {127, 1, {0x7f}}, {128, 2, {0x80, 0x01}}, {16383, 2, {0xff, 0x7f}},
        {16384, 3, {0x80, 0x80, 0x01}},
        {UINT64_MAX, 10, {0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x01}},
    };
    for (size_t i = 0; i < sizeof cases / sizeof cases[0]; i++) {
        uint8_t label[10];
        size_t len = attempt_label(label, cases[i].attempt);
        if (len != cases[i].len || memcmp(label, cases[i].bytes, len)) return 0;
    }
    uint8_t msg[4] = {7, 0, 0, 0}, mu[64], seed[40], salt[40], expected[40];
    if (!fndsa_compute_mu(mu, k->hashes, NULL, 0, FNDSA_HASH_ID_RAW, msg, sizeof msg)) return 0;
    shake_context sc;
    derive_hedged_seed(&sc, seed, k, mu, entropy);
    for (unsigned c = 1; c <= 2; c++) {
        attempt_result(k, 7, cases[c].attempt, salt);
        shake_init(&sc, 256); shake_inject(&sc, seed, 40); shake_inject(&sc, cases[c].bytes, cases[c].len);
        shake_flip(&sc); shake_extract(&sc, expected, 40);
        if (memcmp(salt, expected, 40)) return 0;
    }
    return 1;
}

static int check_center_limits(void)
{
    unsigned bad = 0;
    if (checked_integer(-32748, &bad) != -32748 || checked_integer(32746, &bad) != 32746 || bad)
        return 0;
    if (checked_integer(-32749, &bad) != 0 || !bad)
        return 0;
    if (checked_integer(1, &bad) != 1 || !bad)
        return 0;
    bad = 0;
    return checked_integer(32747, &bad) == 0 && bad;
}

int main(int argc, char **argv)
{
    if (!check_center_limits()) {
        fprintf(stderr, "center range check failed\n");
        return 1;
    }
    if (argc != 2) { fprintf(stderr, "usage: attempt KEYS_DIRECTORY\n"); return 2; }
    static uint8_t sk[4096], pk[4096];
    size_t sk_len = load(argv[1], "key", sk, sizeof sk), pk_len = load(argv[1], "public", pk, sizeof pk);
    size_t key_len = falcon_expanded_key_size(9);
    uint8_t *expanded = malloc(key_len);
    if (!expanded || falcon_prepare_q64(sk, sk_len, expanded, key_len) != 1) return 3;
    falcon_signing_key *k = falcon_signing_key_new(expanded, key_len);
    if (!k) return 3;
    if (!check_labels(k)) { fprintf(stderr, "attempt label mismatch\n"); return 9; }
    puts("attempt labels 0, 127, 128, 16383, 16384, 2^64-1 and the salts of attempts 127 and 128 match");
    const uint64_t last = UINT64_MAX;
    uint8_t sig[666], untouched[666], salt[40];
    memset(untouched, 0x5a, sizeof untouched);
    /* A failed signing call clears the 666 signature bytes. */

    uint32_t m = find_message_for_attempt_result(k, last - 1, 1);
    attempt_result(k, m, last - 1, salt);
    if (sign_message(k, m, last - 1, sig, sizeof sig) != sizeof sig || memcmp(sig + 1, salt, 40) ||
        fndsa_verify(sig, sizeof sig, pk, pk_len, NULL, 0, FNDSA_HASH_ID_RAW,
                     (uint8_t[]){(uint8_t)m, (uint8_t)(m >> 8), (uint8_t)(m >> 16), (uint8_t)(m >> 24)}, 4) != 1) {
        fprintf(stderr, "accepted attempt 2^64-2 (message %u): signing failed\n", m); return 5;
    }
    printf("attempt 2^64-2 accepted (message %u): signature with its salt, verified\n", m);

    m = find_message_for_attempt_result(k, last - 1, 0);
    memcpy(sig, untouched, sizeof sig);
    if (sign_message(k, m, last - 1, sig, sizeof sig) != 0 || !all_zero(sig, sizeof sig)) {
        fprintf(stderr, "rejected attempt 2^64-2 (message %u): signing did not fail cleanly\n", m); return 6;
    }
    printf("attempt 2^64-2 rejected (message %u): signing fails at attempt 2^64-1, output cleared\n", m);

    for (int want = 1; want >= 0; want--) {
        m = find_message_for_attempt_result(k, last, want);
        memcpy(sig, untouched, sizeof sig);
        if (sign_message(k, m, last, sig, sizeof sig) != 0 || !all_zero(sig, sizeof sig)) {
            fprintf(stderr, "attempt 2^64-1 (message %u): signing did not fail cleanly\n", m); return 7;
        }
        /* A counter that wrapped would continue with attempt 0, which signs
         * this message. */
        if (sign_message(k, m, 0, sig, sizeof sig) != sizeof sig) {
            fprintf(stderr, "message %u: signing from attempt 0 failed\n", m); return 8;
        }
        printf("attempt 2^64-1 %s (message %u): signing fails, output cleared; signing from attempt 0 succeeds\n",
               want ? "accepted" : "rejected", m);
    }
    /* Rejected lengths and missing inputs leave sig unwritten. */
    {
        uint8_t msg[4] = {0}, ctx[256] = {0};
        size_t tmp_len = falcon_sign_tmp_size(9);
        uint8_t *tmp = malloc(tmp_len);
        if (!tmp) return 3;
        memcpy(sig, untouched, sizeof sig);
        if (falcon_sign_tmp(k, NULL, 0, msg, 4, entropy, sig, sizeof sig, tmp, tmp_len - 1) != 0 ||
            falcon_sign_tmp(k, NULL, 0, msg, 4, entropy, sig, sizeof sig - 1, tmp, tmp_len) != 0 ||
            falcon_sign_tmp(k, ctx, 256, msg, 4, entropy, sig, sizeof sig, tmp, tmp_len) != 0 ||
            falcon_sign_tmp(k, NULL, 1, msg, 4, entropy, sig, sizeof sig, tmp, tmp_len) != 0 ||
            falcon_sign_tmp(k, NULL, 0, NULL, 1, entropy, sig, sizeof sig, tmp, tmp_len) != 0 ||
            memcmp(sig, untouched, sizeof sig)) {
            fprintf(stderr, "invalid arguments accepted or sig was written\n"); return 10;
        }
        if (falcon_sign_tmp(k, ctx, 255, NULL, 0, entropy, sig, sizeof sig, tmp, tmp_len) != sizeof sig ||
            !fndsa_verify(sig, sizeof sig, pk, pk_len, ctx, 255, FNDSA_HASH_ID_RAW, NULL, 0)) {
            fprintf(stderr, "empty message with 255-byte context failed\n"); return 10;
        }
        free(tmp);
        puts("rejected arguments leave sig unwritten");
    }
    falcon_signing_key_free(k);
    free(expanded);
    if (!check_workspace(argv[1])) return 11;
    puts("attempt-index test passed");
    return 0;
}
