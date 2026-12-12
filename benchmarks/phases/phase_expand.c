/* Expansion driver of the phase measurement, for P (-DPORNIN,
 * fndsa_expand_signkey) and O (falcon_prepare_q64_tmp, then opening the
 * signing context, as benchmarks/table1/clock_api.c times it). Before each
 * call the phase accumulators are cleared; right after the call (for O,
 * after opening the context) the driver closes the open phase and reads the
 * outer thread CPU time. The context is closed outside the timer. The first
 * expanded key is written to EXPANDED. One line per timed call:
 *   index,outer_ns,p0,p1,p2,p3
 * Usage: phase_expand LOGN WARMUPS ROUNDS KEY EXPANDED */
#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "fndsa.h"
#if !defined(PORNIN)
#include "falcon_q64.h"
size_t falcon_expanded_key_size(unsigned logn);
#endif
#include "phase.h"

uint64_t falcon_phase_ns[FALCON_PHASE_COUNT];
uint32_t falcon_phase_entries[FALCON_PHASE_COUNT];
unsigned falcon_phase_open;
uint64_t falcon_phase_since;

static uint64_t thread_ns(void)
{
    struct timespec t;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t)) exit(3);
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

static unsigned char *read_key(const char *path, size_t *size)
{
    FILE *file = fopen(path, "rb");
    if (!file || fseek(file, 0, SEEK_END)) exit(4);
    long length = ftell(file);
    if (length <= 0 || fseek(file, 0, SEEK_SET)) exit(4);
    *size = (size_t)length;
    unsigned char *bytes = malloc(*size);
    if (!bytes || fread(bytes, 1, *size, file) != *size || fclose(file)) exit(4);
    return bytes;
}

int main(int argc, char **argv)
{
    if (argc != 6) return 2;
    unsigned logn = atoi(argv[1]), warmups = atoi(argv[2]), rounds = atoi(argv[3]);
    size_t sk_len;
    unsigned char *sk = read_key(argv[4], &sk_len);
#if defined(PORNIN)
    size_t out_len = FNDSA_EXP_KEY_SIZE(logn), key_len = (size_t)(3 * logn + 25) * ((size_t)1 << logn) + 105;
    unsigned char *out = malloc(out_len);
    if (!out) return 5;
#else
    size_t out_len = falcon_expanded_key_size(logn), tmp_len = falcon_prepare_q64_tmp_size(logn);
    unsigned char *out = malloc(out_len), *tmp = malloc(tmp_len);
    if (!out || !tmp) return 5;
#endif
    for (unsigned i = 0; i < warmups + rounds; i++) {
        memset(falcon_phase_ns, 0, sizeof falcon_phase_ns);
        memset(falcon_phase_entries, 0, sizeof falcon_phase_entries);
        uint64_t t = thread_ns();
#if defined(PORNIN)
        unsigned char *key = fndsa_expand_signkey(sk, sk_len, out, out_len);
        PHASE_END();
        uint64_t elapsed = thread_ns() - t;
        if (!key) return 6;
        if (i == 0) {
            FILE *f = fopen(argv[5], "wb");
            if (!f || fwrite(key, 1, key_len, f) != key_len || fclose(f)) return 8;
        }
#else
        int ok = falcon_prepare_q64_tmp(sk, sk_len, out, out_len, tmp, tmp_len);
        falcon_signing_key *key = ok ? falcon_signing_key_new(out, out_len) : NULL;
        PHASE_END();
        uint64_t elapsed = thread_ns() - t;
        if (!key) return 6;
        falcon_signing_key_free(key);
        if (i == 0) {
            FILE *f = fopen(argv[5], "wb");
            if (!f || fwrite(out, 1, out_len, f) != out_len || fclose(f)) return 8;
        }
#endif
        if (i >= warmups) {
            printf("%u,%llu", i - warmups, (unsigned long long)elapsed);
            for (unsigned p = 0; p < 4; p++) printf(",%llu", (unsigned long long)falcon_phase_ns[p]);
            printf("\n");
        }
    }
    free(out);
    free(sk);
#if !defined(PORNIN)
    free(tmp);
#endif
    return 0;
}
