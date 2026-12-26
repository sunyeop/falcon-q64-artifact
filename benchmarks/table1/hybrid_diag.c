/* Non-timed diagnostics of Pornin+SamplerZAC (H). Built twice from the same
 * source: with the units of the H diagnostic tree (pornin_samplerzac.py,
 * apply and apply_diagnostics) and -DHYBRID -DHYBRID_DIAG, and with the
 * unmodified Pornin units.
 *
 *   hybrid_diag run KEYS_DIR ROUNDS OUTPUT TRACE REJECT_FIRST DEGREE:KEY...
 * For each key: expand the secret key with fndsa_expand_signkey, report the
 * stored leaf inverse widths against [V-, V+], sign ROUNDS messages with the
 * inputs of benchmarks/sign_only.c and verify every signature with Pornin's
 * verifier. The expanded keys and signatures are appended to OUTPUT. The H
 * build also writes TRACE (one line per record): K degree key, M round,
 * A counter nonce (each attempt), B raw block (each refill, before
 * decoding), P slot t0 t1 leaf w0 w1 reserve (each pair: the completed
 * centers and the stored width as rx words, the integers before narrowing,
 * the reserve counter after the draw), S verified. With REJECT_FIRST = 1
 * the norm test of attempt 0 is skipped as a rejection, so every signature
 * comes from attempt 1 or later. One JSON object per key on stdout.
 *
 *   hybrid_diag synth CASES RESULTS     (H build only)
 * Synthetic inputs of the adapter on a caller-filled block: lines
 * "C logn raw_hex" start a case (raw 376-byte block, decoded with
 * q64_decode_block), lines "Q slot t0 t1 leaf" (rx words) call the adapter at
 * that slot (1 to 63, so no refill). RESULTS gets "R z0 z1 reserve" per Q. */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "fndsa.h"
#include "params.h"
#if defined(HYBRID)
#include "sign_inner.h"
#include "direct_leaf.h"
extern unsigned long long hyb_pairs, hyb_refills, hyb_projected;
extern int64_t hyb_center_min, hyb_center_max, hyb_z_min, hyb_z_max;
void hyb_pair_test(sampler_state *ss, const rx t0, const rx t1, const rx leaf, int32_t *z0, int32_t *z1);
#endif

static FILE *trace;
int hyb_reject_first;

#if defined(HYBRID)
static void hex(const uint8_t *p, size_t len)
{
    for (size_t i = 0; i < len; i++) fprintf(trace, "%02x", p[i]);
}

void hyb_trace_attempt(unsigned counter, const uint8_t *nonce)
{
    if (!trace) return;
    fprintf(trace, "A %u ", counter);
    hex(nonce, 40);
    fputc('\n', trace);
}

void hyb_trace_block(const uint8_t *raw)
{
    if (!trace) return;
    fputs("B ", trace);
    hex(raw, FALCON_GROUP_RANDOM_BYTES);
    fputc('\n', trace);
}

void hyb_trace_pair(unsigned slot, const uint32_t *t0, const uint32_t *t1, const uint32_t *leaf,
                    int64_t w0, int64_t w1, const uint8_t *group)
{
    if (!trace) return;
    uint32_t reserve;
    memcpy(&reserve, group + FALCON_GROUP_RANDOM_BYTES, 4);
    fprintf(trace, "P %u %" PRIu32 " %" PRIu32 " %" PRIu32 " %" PRIu32 " %" PRIu32 " %" PRIu32
            " %" PRIu32 " %" PRIu32 " %" PRIu32 " %" PRId64 " %" PRId64 " %" PRIu32 "\n",
            slot, t0[0], t0[1], t0[2], t1[0], t1[1], t1[2], leaf[0], leaf[1], leaf[2], w0, w1, reserve);
}

static int synth(const char *cases, const char *results)
{
    FILE *in = fopen(cases, "r"), *out = fopen(results, "w");
    if (!in || !out) return 2;
    static char line[2048];
    sampler_state ss;
    memset(&ss, 0, sizeof ss);
    while (fgets(line, sizeof line, in)) {
        if (line[0] == 'C') {
            unsigned logn;
            char raw[2 * FALCON_GROUP_RANDOM_BYTES + 1];
            if (sscanf(line, "C %u %752s", &logn, raw) != 2) return 3;
            memset(ss.group, 0, sizeof ss.group);
            for (unsigned i = 0; i < FALCON_GROUP_RANDOM_BYTES; i++) {
                unsigned b;
                sscanf(raw + 2 * i, "%2x", &b);
                ss.group[i] = (uint8_t)b;
            }
            ss.logn = logn;
            q64_decode_block(ss.group, logn);
        } else if (line[0] == 'Q') {
            unsigned slot;
            rx t0, t1, leaf;
            if (sscanf(line, "Q %u %" SCNu32 " %" SCNu32 " %" SCNu32 " %" SCNu32 " %" SCNu32 " %" SCNu32
                       " %" SCNu32 " %" SCNu32 " %" SCNu32, &slot, &t0[0], &t0[1], &t0[2], &t1[0], &t1[1],
                       &t1[2], &leaf[0], &leaf[1], &leaf[2]) != 10 || slot == 0 || slot > 63) return 3;
            ss.off = 63 - slot;
            int32_t z0, z1;
            hyb_pair_test(&ss, t0, t1, leaf, &z0, &z1);
            uint32_t reserve;
            memcpy(&reserve, ss.group + FALCON_GROUP_RANDOM_BYTES, 4);
            fprintf(out, "R %" PRId32 " %" PRId32 " %" PRIu32 "\n", z0, z1, reserve);
        }
    }
    fclose(in);
    return fclose(out) != 0;
}
#endif

static size_t load(const char *dir, unsigned n, unsigned k, const char *kind, uint8_t *buf, size_t cap)
{
    char path[4096];
    snprintf(path, sizeof path, "%s/case_%u_%02u/%s_%u.bin", dir, n, k, kind, n);
    FILE *f = fopen(path, "rb");
    if (!f) { fprintf(stderr, "cannot open %s\n", path); exit(3); }
    size_t len = fread(buf, 1, cap, f);
    fclose(f);
    return len;
}

int main(int argc, char **argv)
{
#if defined(HYBRID)
    if (argc == 4 && !strcmp(argv[1], "synth")) return synth(argv[2], argv[3]);
#endif
    if (argc < 8 || strcmp(argv[1], "run")) return 2;
    unsigned rounds = (unsigned)atoi(argv[3]);
    FILE *out = fopen(argv[4], "wb");
    if (!out) return 2;
#if defined(HYBRID)
    trace = fopen(argv[5], "w");
    if (!trace) return 2;
#endif
    hyb_reject_first = atoi(argv[6]);
    for (int a = 7; a < argc; a++) {
        unsigned n, k;
        if (sscanf(argv[a], "%u:%u", &n, &k) != 2 || (n != 512 && n != 1024)) return 2;
        unsigned logn = n == 512 ? 9 : 10;
        static uint8_t sk[4096], pk[4096], sig[1280];
        size_t sl = load(argv[2], n, k, "key", sk, sizeof sk), pl = load(argv[2], n, k, "public", pk, sizeof pk);
        size_t el = FNDSA_EXP_KEY_SIZE(logn), tl = ((size_t)34 << logn) + 31;
        uint8_t *buf = malloc(el), *tmp = malloc(tl);
        uint8_t *ek = buf && tmp ? fndsa_expand_signkey(sk, sl, buf, el) : NULL;
        if (!ek) return 4;
        fwrite(ek, 1, (size_t)(3 * logn + 25) * n + 105, out);
        uint64_t vmin = falcon_isigma_min(logn), vmax = falcon_isigma_max(logn), wmin = UINT64_MAX, wmax = 0;
        unsigned outside = 0;
        const uint8_t *leaves = ek + 1 + 16 * (size_t)n;
        for (unsigned i = 0; i < n; i++) {
            uint32_t w[3];
            memcpy(w, leaves + 12 * (size_t)i, 12);
            uint64_t v = (uint64_t)w[0] | ((uint64_t)w[1] << 32);
            outside += w[2] != 0 || v < vmin || v > vmax;
            if (w[2] == 0) { if (v < wmin) wmin = v; if (v > wmax) wmax = v; }
        }
        unsigned verified = 0;
#if defined(HYBRID)
        unsigned retried = 0, attempts = 0, schedule = 1;
        hyb_projected = 0;
        hyb_center_min = hyb_z_min = INT64_MAX;
        hyb_center_max = hyb_z_max = INT64_MIN;
        fprintf(trace, "K %u %u\n", n, k);
#endif
        for (unsigned r = 0; r < rounds; r++) {
            uint8_t msg[4], seed[40];
            for (unsigned j = 0; j < 4; ++j) msg[j] = (uint8_t)(r >> (8*j));
            for (unsigned j = 0; j < 40; ++j) seed[j] = (uint8_t)(67*r + 17*k + 103*j + (r >> 8));
#if defined(HYBRID)
            fprintf(trace, "M %u\n", r);
            hyb_pairs = hyb_refills = 0;
#endif
            size_t got = fndsa_signexp_seeded_temp(ek, NULL, 0, FNDSA_HASH_ID_RAW, msg, sizeof msg, seed, sizeof seed,
                                                   sig, sizeof sig, tmp, tl);
            int ok = got == FNDSA_SIGNATURE_SIZE(logn) &&
                fndsa_verify_temp(sig, got, pk, pl, NULL, 0, FNDSA_HASH_ID_RAW, msg, sizeof msg, tmp, tl);
            verified += ok;
            fwrite(sig, 1, FNDSA_SIGNATURE_SIZE(logn), out);
#if defined(HYBRID)
            fprintf(trace, "S %d\n", ok);
            unsigned att = (unsigned)(hyb_pairs / n);
            schedule &= hyb_pairs % n == 0 && hyb_refills * 64 == hyb_pairs && att >= 1;
            attempts += att;
            retried += att > 1;
#endif
        }
        printf("{\"degree\": %u, \"key\": %u, \"signatures\": %u, \"verified\": %u, "
               "\"widths\": {\"count\": %u, \"outside\": %u, \"min\": %" PRIu64 ", \"max\": %" PRIu64
               ", \"vmin\": %" PRIu64 ", \"vmax\": %" PRIu64 "}",
               n, k, rounds, verified, n, outside, wmin, wmax, vmin, vmax);
#if defined(HYBRID)
        printf(", \"attempts\": %u, \"retried\": %u, \"schedule_ok\": %s, \"projected\": %llu, "
               "\"center_floor\": [%" PRId64 ", %" PRId64 "], \"z\": [%" PRId64 ", %" PRId64 "]",
               attempts, retried, schedule ? "true" : "false", hyb_projected,
               hyb_center_min, hyb_center_max, hyb_z_min, hyb_z_max);
#endif
        printf("}\n");
        free(buf);
        free(tmp);
    }
#if defined(HYBRID)
    if (fclose(trace)) return 8;
#endif
    return fclose(out) != 0;
}
