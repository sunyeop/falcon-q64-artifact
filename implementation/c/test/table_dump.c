/* Dump of the constant tables and of the conversions of signed values to
 * residues modulo q' and q, compared with the Rust tables by
 * validation/compare_tables.py. Each line is a table name followed by its
 * words in decimal. The conversion lines hold mq2poly_signed_to_mod and
 * mqpoly_signed_to_int applied to every 16-bit value from -32768 to 32767,
 * through the path of this build (scalar, or SIMD in the AVX2 build).
 * Usage: table_dump OUTPUT */
#include <stdio.h>
#include "params.h"
#include "sign_inner.h"
#include "gram_ntt.c"
#include "lifted_tables.h"
#include "tables.h"

extern const rx fndsa_X_MINUS_1_OVER_X_PLUS_1_TIMES_I[];

static void put_i128(FILE *out, __int128 v)
{
    char digits[48];
    int len = 0;
    unsigned __int128 u = v < 0 ? -(unsigned __int128)v : (unsigned __int128)v;
    do { digits[len++] = (char)('0' + (int)(u % 10)); u /= 10; } while (u);
    fputc(' ', out);
    if (v < 0) fputc('-', out);
    while (len) fputc(digits[--len], out);
}

static void put_twiddles(FILE *out, const char *name, const twiddle *t, size_t len)
{
    fputs(name, out);
    for (size_t i = 0; i < len; i++) { put_i128(out, t[i].value); put_i128(out, t[i].quotient); }
    fputc('\n', out);
}

static void put_words(FILE *out, const char *name, const __int128 *t, size_t len)
{
    fputs(name, out);
    for (size_t i = 0; i < len; i++) put_i128(out, t[i]);
    fputc('\n', out);
}

static void put_u16(FILE *out, const char *name, const uint16_t *t, size_t len)
{
    fputs(name, out);
    for (size_t i = 0; i < len; i++) put_i128(out, t[i]);
    fputc('\n', out);
}

int main(int argc, char **argv)
{
    if (argc != 2) { fprintf(stderr, "usage: table_dump OUTPUT\n"); return 2; }
    FILE *out = fopen(argv[1], "w");
    if (!out) { perror(argv[1]); return 2; }
    put_twiddles(out, "expansion.q_inverse", q_inverse, 1024);
    twiddle scales[2] = { inverse_scale(512), inverse_scale(1024) };
    put_twiddles(out, "expansion.q_scale", scales, 2);
    put_twiddles(out, "expansion.lift_forward", lift_forward, 1024);
    put_twiddles(out, "expansion.lift_inverse", lift_inverse, 1024);
    put_twiddles(out, "expansion.lift_scale", lift_scale, 2);
    put_words(out, "expansion.q64_wr", q64_wr, 512);
    put_words(out, "expansion.q64_wi", q64_wi, 512);
    put_words(out, "expansion.q64_pr", q64_pr, 512);
    fputs("signing.x_SIN", out);
    for (size_t i = 0; i < 512; i++) put_i128(out, x_SIN[i]);
    fputs("\nsigning.slopes", out);
    for (size_t i = 0; i < 512; i++) {
        const uint32_t *w = fndsa_X_MINUS_1_OVER_X_PLUS_1_TIMES_I[i];
        const __int128 high = (int32_t)w[2];
        put_i128(out, high * ((__int128)1 << 64) + ((__int128)w[1] << 32) + w[0]);
    }
    fputc('\n', out);
    put_u16(out, "mq.GM", mq_GM, 1024);
    put_u16(out, "mq.iGM", mq_iGM, 1024);
    put_u16(out, "mq2.GM", mq2_GM, 1024);
    put_u16(out, "mq2.iGM", mq2_iGM, 1024);
    for (unsigned logn = 9; logn <= 10; logn++) {
        fprintf(out, "params.%u", 1u << logn);
        put_i128(out, falcon_isigma_min(logn));
        put_i128(out, falcon_isigma_max(logn));
        put_i128(out, falcon_isigma_scale(logn));
        fputc('\n', out);
    }
    static uint16_t d[65536];
    for (size_t i = 0; i < 65536; i++) d[i] = (uint16_t)(i + 32768);
    for (size_t i = 0; i < 65536; i += 1024) mq2poly_signed_to_mod(10, d + i);
    put_u16(out, "conversion.mq2_signed_to_int", d, 65536);
    for (size_t i = 0; i < 65536; i++) d[i] = (uint16_t)(i + 32768);
    for (size_t i = 0; i < 65536; i += 1024) mqpoly_signed_to_int(10, d + i);
    put_u16(out, "conversion.mq_signed_to_int", d, 65536);
    return fclose(out) != 0;
}
