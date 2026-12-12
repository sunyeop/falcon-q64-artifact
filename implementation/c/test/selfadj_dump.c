/* Word dump of the corrected real self-adjoint FFT for
 * validation/selfadj_oracle.py. Reads lines from stdin:
 *   M i x          the corrected product of the rx word x (a signed integer,
 *                  the value times 2^64) by the constant i (0: sqrt(2),
 *                  2..511: RNJ[i]); prints "M i x result"
 *   F a0 ... a(N-1) the transform of the first N = n/2 coefficients of a
 *                  self-adjoint polynomial (N = 256 or 512); prints
 *                  "F w0 ... w(N-1)", the Q64 words of the n/2 real values
 *   D a c          one root component of q64_hybrid_spectrum: the Gram word
 *                  a and the cross word c (Q64); prints "D a c bad root",
 *                  bad = hybrid_bad_gram(a) and root the component computed
 *                  with the admitted a (or the dummy denominator q)
 * Integers are signed decimal. spectrum.c is included for its static
 * functions. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "spectrum.c"

static int read_i128(const char **s, __int128 *out)
{
    while (**s == ' ') ++*s;
    int neg = **s == '-';
    if (neg) ++*s;
    if (**s < '0' || **s > '9') return 0;
    unsigned __int128 v = 0;
    while (**s >= '0' && **s <= '9') v = v * 10 + (unsigned)(*(*s)++ - '0');
    *out = neg && v != 0 ? -(__int128)(v - 1) - 1 : (__int128)v;
    return 1;
}

static void print_i128(__int128 x)
{
    char buf[48];
    int i = sizeof buf - 1, neg = x < 0;
    unsigned __int128 v = neg ? -(unsigned __int128)x : (unsigned __int128)x;
    buf[i] = 0;
    do { buf[--i] = (char)('0' + (int)(v % 10)); v /= 10; } while (v);
    if (neg) buf[--i] = '-';
    fputs(buf + i, stdout);
}

static void to_rx(rx d, __int128 x)
{
    const unsigned __int128 u = (unsigned __int128)x;
    d[0] = (uint32_t)u;
    d[1] = (uint32_t)(u >> 32);
    d[2] = (uint32_t)(u >> 64);
}

int main(void)
{
    static char line[1 << 16];
    static int32_t a[512];
    static rx d[512];
    while (fgets(line, sizeof line, stdin)) {
        const char *s = line + 1;
        __int128 v, x;
        if (line[0] == 'M') {
            if (!read_i128(&s, &v) || !read_i128(&s, &x)) return 2;
            const unsigned i = (unsigned)v;
            static const rx SQRT2 = { 4089235721, 1779033703, 1 };
            rx xr, out;
            to_rx(xr, x);
            if (i == 0) mul_public(out, xr, SQRT2, Q64_SQRT2_TAIL);
            else if (i >= 2 && i < 512) mul_public(out, xr, fndsa_RNJ[i], q64_rnj_tail[i]);
            else return 2;
            fputs("M ", stdout); print_i128(v); putchar(' '); print_i128(x); putchar(' ');
            print_i128(rx_word(out)); putchar('\n');
        } else if (line[0] == 'F') {
            unsigned count = 0;
            while (count < 512 && read_i128(&s, &v)) a[count++] = (int32_t)v;
            if (count != 256 && count != 512) return 2;
            selfadj_fft(count == 256 ? 9 : 10, d, a);
            fputs("F", stdout);
            for (unsigned j = 0; j < count; j++) { putchar(' '); print_i128(rx_word(d[j])); }
            putchar('\n');
        } else if (line[0] == 'D') {
            if (!read_i128(&s, &v) || !read_i128(&s, &x)) return 2;
            /* The admission and division steps of q64_hybrid_spectrum. */
            const unsigned invalid = hybrid_bad_gram(v);
            const q64_u128 mask = (q64_u128)0 - invalid;
            const q64_u128 admitted = ((q64_u128)v & ~mask) | (((q64_u128)FALCON_Q << 64) & mask);
            const q64_newton_root r = newton_root_prepare(admitted);
            fputs("D ", stdout); print_i128(v); putchar(' '); print_i128(x);
            printf(" %u ", invalid); print_i128(newton_round_root(x, &r)); putchar('\n');
        } else {
            return 2;
        }
    }
    return 0;
}
