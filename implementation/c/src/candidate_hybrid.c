/* Key expansion. The q² transforms of f, g and F give h = g/f and G modulo q,
 * the integer Gram polynomial a = f f* + g g* and the integer cross
 * polynomial B = F f* + G g*. */
#include "candidate.h"
#include "prepare.h"

#include "gram_ntt.c"
#include <stdlib.h>
#include <string.h>

typedef struct {
    const uint8_t *next;
    uint32_t bits;
    unsigned count;
} bit_reader;

/* The secret-key encoding packs f and g little-endian. The bit count is public. */
static inline uint16_t unpack(bit_reader *r, unsigned bits)
{
    while (r->count < bits) {
        r->bits |= (uint32_t)(*r->next++) << r->count;
        r->count += 8;
    }
    uint16_t x = (uint16_t)(r->bits & ((1u << bits) - 1));
    r->bits >>= bits;
    r->count -= bits;
    return x;
}
static inline int8_t unpack_signed(bit_reader *r, unsigned bits)
{
    int32_t x = unpack(r, bits);
    return (int8_t)(x - 2 * (x & (1 << (bits - 1))));
}

enum { M = Q * Q };
_Static_assert(4 * M < INT32_MAX, "Shoup butterfly bounds");
#include "lifted_tables.h"

int32_t *q64_gram_input(unsigned n, __int128 *workspace);
int q64_hybrid_spectrum(unsigned n, const int32_t *gram, const int32_t *cross,
                        __int128 *diag, __int128 *root, __int128 *workspace);

/* The inverse transform of gram_ntt.c modulo q², with the q² scale. */
static void lift_inverse_scalar(uint32_t *a, size_t n)
{
    for (size_t m = n / 2, len = 2; m > 0; m /= 2, len *= 2) {
        for (size_t i = 0; i < m; ++i) {
            uint32_t *b = a + i * len;
            const twiddle tw = lift_inverse[m + i];
            for (size_t k = 0; k < len / 2; ++k) {
                const uint32_t u = reduce(b[k], 2 * M);
                const uint32_t v = reduce(b[k + len / 2], 2 * M);
                b[k] = u + v;
                b[k + len / 2] = product(u + 2 * M - v, tw, M);
            }
        }
    }
    const twiddle scale = lift_scale[n == 1024];
    for (size_t i = 0; i < n; ++i)
        a[i] = reduce(product(a[i], scale, M), M);
}

#if GRAM_AVX2
static __attribute__((target("avx2"))) void lift_inverse_avx2(uint32_t *a, size_t n)
{
    const __m256i mod = _mm256_set1_epi32(M), twice = _mm256_set1_epi32(2 * M);
    for (size_t half = 1, m = n / 2; m; half *= 2, m /= 2)
        stage8(a, n, lift_inverse + m, half, mod, twice, 1);
    const twiddle scale = lift_scale[n == 1024];
    const __m256i w = _mm256_set1_epi32(scale.value);
    const __m256i shoup = _mm256_set1_epi32(scale.quotient);
    for (size_t k = 0; k < n; k += 8)
        store8(a + k, reduce8(mul_tw8(load8(a + k), w, shoup, mod), mod));
}
#endif

static void lift_invert(uint32_t *a, size_t n)
{
#if GRAM_AVX2
    if (use_gram_avx2()) {
        lift_inverse_avx2(a, n);
        return;
    }
#endif
    lift_inverse_scalar(a, n);
}

/* x^(q-2) mod q; the exponent is public. */
static uint32_t inverse_q(uint32_t x)
{
    uint32_t r = 1;
    for (int bit = 13; bit >= 0; --bit) {
        r = r * r % Q;
        if (((Q - 2) >> bit) & 1)
            r = r * x % Q;
    }
    return r;
}

/* Public key h = g/f modulo q in the NTT domain (batch inversion), then
 * G = F h and the determinant check fG - gF = q modulo q². A zero slot of f
 * (f not invertible) sets bad and is replaced by 1 so the batch inversion
 * stays defined. */
static unsigned bind_lifted(size_t n, const int8_t *f, const int8_t *g,
    const int8_t *big_f, uint16_t *h, uint32_t *buffer)
{
    uint32_t *a = buffer, *b = a + n, *c = b + n, *d = c + n;
    unsigned bad = 0;
    eval(a, f, n, M, lift_forward);
    eval(b, g, n, M, lift_forward);
    eval(c, big_f, n, M, lift_forward);
    uint32_t prefix = 1;
    for (size_t i = 0; i < n; ++i) {
        const uint32_t aq = a[i] % Q, zero = (uint32_t)(aq == 0);
        bad |= zero;
        d[i] = prefix;
        prefix = prefix * (aq + zero) % Q;
    }
    uint32_t inv = inverse_q(prefix);
    for (size_t i = n; i-- > 0;) {
        const uint32_t aq = a[i] % Q, unit = aq + (uint32_t)(aq == 0);
        const uint32_t hi = b[i] % Q * (inv * d[i] % Q) % Q;
        inv = inv * unit % Q;
        h[i] = (uint16_t)hi;
        d[i] = c[i] % Q * hi % Q;
    }
    inverse(d, n, Q, q_inverse);
    for (size_t i = 0; i < n; ++i) {
        const int32_t v = centered(d[i], Q);
        bad |= (unsigned)(v < -127) | (unsigned)(v > 127);
        const uint32_t low = (uint32_t)v & 255;
        d[i] = M + low - 2 * (low & 128);
    }
    forward(d, n, M, lift_forward);
    for (size_t i = 0; i < n; ++i) {
        const uint64_t determinant = (uint64_t)a[i] * d[i]
            + (uint64_t)M * M - Q - (uint64_t)b[i] * c[i];
        bad |= (unsigned)(determinant % M != 0);
    }
    return bad;
}

/* Coefficients 0 to n/2-1 of the Gram polynomial a = f f* + g g* from the
 * q² transforms of f and g left by bind_lifted: slot i and slot n-1-i hold
 * conjugate evaluations, so both receive f_i f_j + g_i g_j (j = n-1-i), and
 * one inverse transform gives a. |a_k| <= |f|^2 + |g|^2 < q²/2, so the
 * centered residues are the coefficients. out holds n words of scratch;
 * the buffers of bind_lifted are left as they are. */
static void gram_coefficients(size_t n, const uint32_t *buffer, int32_t *out)
{
    const uint32_t *a = buffer, *b = a + n;
    uint32_t *z = (uint32_t *)out;
    for (size_t i = 0; i < n / 2; ++i) {
        const size_t j = n - 1 - i;
        const uint32_t v = (uint32_t)(((uint64_t)a[i] * a[j] + (uint64_t)b[i] * b[j]) % M);
        z[i] = v;
        z[j] = v;
    }
    lift_invert(z, n);
    for (size_t i = 0; i < n / 2; ++i)
        out[i] = centered(z[i], M);
}

static int32_t *cross_coefficients(size_t n, uint32_t *buffer)
{
    uint32_t *a = buffer, *b = a + n, *c = b + n, *d = c + n;
    for (size_t i = 0; i < n / 2; ++i) {
        const size_t j = n - 1 - i;
        const uint32_t ci = c[i], cj = c[j];
        c[i] = (uint32_t)(((uint64_t)ci * a[j] + (uint64_t)d[i] * b[j]) % M);
        c[j] = (uint32_t)(((uint64_t)cj * a[i] + (uint64_t)d[j] * b[i]) % M);
    }
    lift_invert(c, n);
    int32_t *out = (int32_t *)a;
    for (size_t i = 0; i < n; ++i)
        out[i] = centered(c[i], M);
    return out;
}

/* The public key is derived from the secret key as in the published
 * implementations, and the expansion also checks fG - gF = q. Like them it
 * copies the stored hash of the public key without recomputing it; a wrong
 * stored hash is not detected and gives signatures that fail verification.
 * The expanded key is written directly into out (which must not overlap
 * sk); if a check or an allocation fails after the arguments are accepted,
 * the first size bytes of out are cleared. */
int falcon_prepare_q64(const uint8_t *sk, size_t sk_len, uint8_t *out, size_t out_len)
{
    /* Header and length checks, the copy of the hashed verifying key and
     * SHAKE256(f || g) as in Pornin's expand_skey (sign_ext.c); our expanded
     * key keeps its own header byte and layout. */
    if (!sk || !out || sk_len < 1)
        return 0;
    const unsigned head = sk[0];
    if ((head & 0xF0) != 0x50)
        return 0;
    const unsigned logn = head & 0x0F;
    if (logn < 9 || logn > 10)
        return 0;
    if (sk_len != FNDSA_SIGN_KEY_SIZE(logn))
        return 0;
    const uint8_t *sign_key_fgF = sk + 1;
    const unsigned bits = fg_nbits(logn);
    const size_t n = (size_t)1 << logn;
    const size_t size = falcon_expanded_key_size(logn), field = (bits << logn) >> 3;
    if (out_len < size)
        return 0;
    out[0] = (uint8_t)(FALCON_KEY_TAG + logn);
    memcpy(out + size - 104, sign_key_fgF + (field << 1) + n, 64);
    shake_context sc;
    shake_init(&sc, 256);
    shake_inject(&sc, sign_key_fgF, field << 1);
    shake_flip(&sc);
    shake_extract(&sc, out + size - 40, 40);
    q64_erase(&sc, sizeof sc);

    const size_t buffers = 4;
    const size_t ntt_bytes = (buffers * sizeof(uint32_t) + 4) * n;
    const size_t word_bytes = (7 * n + n / 2) * sizeof(__int128);
    uint32_t *ntt = q64_take(ntt_bytes);
    if (!ntt) {
        /* the header and both hashes are already in out */
        memset(out, 0, size);
        return 0;
    }
    uint16_t *h = (uint16_t *)(ntt + buffers * n);
    int8_t *f = (int8_t *)(h + n), *g = f + n;
    uint8_t *key = out;
    const int8_t *big_f = (const int8_t *)(sk + 1 + 2 * field);
    __int128 *words = NULL;
    int result = 0;
    bit_reader f_in = {sk + 1, 0, 0}, g_in = {sk + 1 + field, 0, 0};
    unsigned norm = 0;
    for (size_t i = 0; i < n; ++i) {
        const int32_t fi = unpack_signed(&f_in, bits), gi = unpack_signed(&g_in, bits);
        f[i] = (int8_t)fi;
        g[i] = (int8_t)gi;
        key[1 + 2 * n + i] = (uint8_t)fi;
        norm += (unsigned)(fi * fi + gi * gi);
    }
    memcpy(key + 1 + 3 * n, big_f, n);
    const unsigned bad = bind_lifted(n, f, g, big_f, h, ntt) | (unsigned)(norm >= 16823);
    if (bad)
        goto cleanup;
    for (size_t i = 0; i < n; ++i) {
        const unsigned residue = h[i] + Q * (unsigned)(h[i] == 0);
        key[1 + 2 * i] = (uint8_t)residue;
        key[2 + 2 * i] = (uint8_t)(residue >> 8);
    }
    words = q64_take(word_bytes);
    if (!words)
        goto cleanup;
    __int128 *diag = words, *root = diag + n / 2, *work = root + n;
    int32_t *gram = q64_gram_input((unsigned)n, work);
    gram_coefficients(n, ntt, gram);
    const int32_t *cross = cross_coefficients(n, ntt);
    if (!q64_hybrid_spectrum((unsigned)n, gram, cross, diag, root, work))
        goto cleanup;

    for (size_t i = 0; i < n; ++i)
        write_root(key + root_offset(n) + FALCON_ROOT_CELL_BYTES * i, (unsigned __int128)root[i]);
    uint8_t *leaf = key + leaf_offset(n);
    if (!q64_tree((unsigned)n, diag, leaf, leaf + FALCON_WORD_BYTES * n, work))
        goto cleanup;
    result = 1;

cleanup:
    if (!result)
        memset(out, 0, size);
    /* The blocks hold f, g, F, their transforms and the tree words. */
    q64_release_secret(words, word_bytes);
    q64_release_secret(ntt, ntt_bytes);
    return result;
}
