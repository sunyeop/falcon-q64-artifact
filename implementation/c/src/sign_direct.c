/* Signing with an expanded key: a Q32.64 traversal of the tree with SamplerZAC
 * at the leaves. Each signing attempt reads a fresh salt and sampler bytes from its
 * pseudorandom stream and recomputes its target (Falcon+ retry rule). */
#include "sign.h"
#include "erase.h"
#include "direct_leaf.h"
#include "params.h"
#include "prepare.h"
#include <stdlib.h>
#include <string.h>

extern const rx fndsa_X_MINUS_1_OVER_X_PLUS_1_TIMES_I[];

struct falcon_signing_key {
    unsigned logn;
    const uint8_t *h, *root, *leaves, *nodes, *hashes;
};

static uint32_t read32(const uint8_t *p)
{
    return (uint32_t)p[0] | (uint32_t)p[1] << 8 |
           (uint32_t)p[2] << 16 | (uint32_t)p[3] << 24;
}

static uint64_t read64(const uint8_t *p)
{
    return read32(p) | ((uint64_t)read32(p + 4) << 32);
}

/* A node multiplier has 63 fractional bits in a signed 64-bit word. */
static void read_node_multiplier(rx out, const uint8_t *p)
{
    uint64_t g = read64(p);
    out[0] = (uint32_t)(g << 1); out[1] = (uint32_t)(g >> 31);
    out[2] = 0u - (uint32_t)(g >> 63);
}

/* The expanded key already contains SHAKE256(f || g)[40].
 * The caller provides all 40 entropy bytes. Reuse the attempt stream
 * for the hedged seed, as each attempt initializes it afresh. */
static void derive_hedged_seed(shake_context *stream, uint8_t seed[40],
                               const falcon_signing_key *k, const uint8_t mu[64],
                               const uint8_t entropy[40])
{
    shake_init(stream, 256);
    shake_inject(stream, "FNDSAZAC", 8);
    shake_inject(stream, k->hashes + 64, 40);
    shake_inject(stream, mu, 64);
    shake_inject(stream, entropy, 40);
    shake_flip(stream);
    shake_extract(stream, seed, 40);
}

falcon_signing_key *falcon_signing_key_new(const uint8_t *payload, size_t len)
{
    if (!payload || !len) return NULL;
    unsigned logn = payload[0] & 15, format = payload[0] & 0xf0;
    if (!falcon_logn_valid(logn) || format != FALCON_KEY_TAG)
        return NULL;
    size_t n = (size_t)1 << logn, nodes = (logn - 1) * (n / 4);
    if (len != expanded_key_len(logn)) return NULL;
    const uint8_t *h = payload + 1, *root = payload + root_offset(n), *leaves = payload + leaf_offset(n);
    /* Every public-key entry v lies in [1, q] (v - 1 < q) and every leaf
     * word w in [V-, V+] (w - V- <= V+ - V-), unsigned. An int loop
     * counter helps the compiler vectorize this check. */
    const uint64_t lo = falcon_isigma_min(logn), span = falcon_isigma_max(logn) - lo;
    const int count = (int)n;
    unsigned bad = 0;
    for (int i = 0; i < count; i++) {
        const uint32_t v = h[2*i] | (uint32_t)h[2*i+1] << 8;
        const uint64_t isigma = read64(leaves + (size_t)i * FALCON_WORD_BYTES);
        bad |= (unsigned)(v - 1u >= 12289u) | (unsigned)(isigma - lo > span);
    }
    if (bad) return NULL;
    falcon_signing_key *k = malloc(sizeof *k);
    if (!k) return NULL;
    k->logn = logn; k->h = h;
    k->root = root; k->leaves = leaves; k->nodes = leaves + FALCON_WORD_BYTES * n;
    k->hashes = k->nodes + FALCON_WORD_BYTES * nodes;
    return k;
}

void falcon_signing_key_free(falcon_signing_key *key)
{
    if (key) { q64_erase(key, sizeof *key); free(key); }
}

struct walk_state {
    const falcon_signing_key *key;
    shake_context *stream;
    int16_t *z;
    void *scratch;
    unsigned cursor, right_tree, bad_center;
};

/* The leaf adds an offset in [-18, 19] to the floor of the center.
 * Keep the result in [-32766, 32765]. For an out-of-range floor,
 * continue with zero and flag the call for failure after the walk. */
static inline int32_t checked_integer(int32_t integer, unsigned *bad)
{
    unsigned good = (integer >= -32748) & (integer <= 32746);
    *bad |= good ^ 1;
    return integer * (int)good;
}

static inline __attribute__((always_inline)) void leaf(struct walk_state *st, rx *t, unsigned zero, unsigned j)
{
    const falcon_signing_key *k = st->key;
    unsigned h = 1u << (k->logn - 1), pos = --st->cursor;
    uint64_t isigma = read64(k->leaves + FALCON_WORD_BYTES * (pos + st->right_tree * h));
    rx mu[2];
    uint64_t fractional[2];
    int32_t safe_integer[2], offset[2];
    for (unsigned i = 0; i < 2; ++i) {
        int d = st->z[j + i*h];
        /* d is a centered residue modulo q, |d| <= 6144. On that range this
         * equals round(2^64 d / q) (2^64 = 1501077717772768 q + 5664), and the
         * top limb is the sign of d; enumerating all 12289 values of d in
         * this range confirms the identity. */
        int32_t correction=(int32_t)(((int64_t)d*61860950 + (INT64_C(1)<<26))>>27);
        uint64_t raw = (uint64_t)(int64_t)d * UINT64_C(1501077717772768) + (uint64_t)(int64_t)correction;
        mu[i][0]=(uint32_t)raw; mu[i][1]=(uint32_t)(raw>>32);
        mu[i][2]=0u-(uint32_t)(d<0);
        if (!zero) rx_add(mu[i], mu[i], t[i]);
        safe_integer[i] = checked_integer(rx_floor(mu[i]), &st->bad_center);
        fractional[i] = rx_ufrac(mu[i]);
    }
    next_pair_from_stream(isigma, fractional, st->stream, offset, st->scratch, pos, k->logn);
    for (unsigned i = 0; i < 2; ++i) {
        st->z[j + i*h] = (int16_t)(safe_integer[i] + offset[i]);
        t[i][0] = mu[i][0];
        t[i][1] = mu[i][1];
        t[i][2] = (uint32_t)-offset[i];
    }
}

static inline __attribute__((always_inline)) void
correct_body(rx *out, const rx *a, const uint8_t *gamma, size_t h)
{
    for (size_t i = 0; i < h; i++) {
        rx coefficient, re, im;
        read_node_multiplier(coefficient, gamma + i * FALCON_WORD_BYTES);
        const uint32_t *s = fndsa_X_MINUS_1_OVER_X_PLUS_1_TIMES_I[h+i];
        int32_t hi = rx_floor(s);
        if (hi < -1 || hi > 1 || (hi == 1 && rx_ufrac(s) != 0)) {
            s = fndsa_X_MINUS_1_OVER_X_PLUS_1_TIMES_I[h+(i^1)];
            rx_mul(re, a[i], s); rx_sub(re, re, a[h+i]);
            rx_mul(im, a[h+i], s); rx_add(im, im, a[i]);
        } else {
            rx_mul(re, a[h+i], s); rx_add(re, re, a[i]);
            rx_mul(im, a[i], s); rx_sub(im, a[h+i], im);
        }
        rx_mul(out[i], re, coefficient); rx_mul(out[h+i], im, coefficient);
    }
}

static inline __attribute__((always_inline)) void
split_into_body(unsigned logn, const rx *f, rx *f0, rx *f1)
{
    if (logn == 2) {
        rx t_re, t_im, u_re, u_im;
        rx_add(t_re, f[0], f[1]);
        rx_sub(u_re, f[0], f[1]);
        rx_add(t_im, f[2], f[3]);
        rx_sub(u_im, f[2], f[3]);
        rx_half(f0[0], t_re);
        rx_half(f0[1], t_im);
        uint64_t s = x_SIN[1];
        rx t0, t1;
        rx_mul_ufrac(t0, u_re, s);
        rx_mul_ufrac(t1, u_im, s);
        rx_add(u_re, t0, t1);
        rx_sub(u_im, t1, t0);
        rx_half(f1[0], u_re);
        rx_half(f1[1], u_im);
        return;
    }
    size_t hn = (size_t)1 << (logn - 1);
    size_t qn = hn >> 1;

    /* Emit packed children directly into disjoint destinations. */
    for (size_t i = 0; i < qn; i += 2) {
        size_t j = i << 1;
        rx t_re, t_im, u_re, u_im;
        rx t0, t1, t2, t3;
        uint64_t s_re = x_SIN[hn - 1 - (i >> 1)];
        uint64_t s_im = x_SIN[qn + (i >> 1)];

        rx_add(t_re, f[j + 0], f[j + 1]);
        rx_sub(u_re, f[j + 0], f[j + 1]);
        rx_add(t_im, f[j + 0 + hn], f[j + 1 + hn]);
        rx_sub(u_im, f[j + 0 + hn], f[j + 1 + hn]);

        rx_half(f0[i], t_re);
        rx_half(f0[i + qn], t_im);
        rx_mul_ufrac(t0, u_re, s_re);
        rx_mul_ufrac(t1, u_im, s_im);
        rx_mul_ufrac(t2, u_re, s_im);
        rx_mul_ufrac(t3, u_im, s_re);
        rx_add(u_re, t0, t1);
        rx_sub(u_im, t3, t2);
        rx_half(f1[i], u_re);
        rx_half(f1[i + qn], u_im);

        rx_add(t_re, f[j + 2], f[j + 3]);
        rx_sub(u_re, f[j + 2], f[j + 3]);
        rx_add(t_im, f[j + 2 + hn], f[j + 3 + hn]);
        rx_sub(u_im, f[j + 2 + hn], f[j + 3 + hn]);

        rx_half(f0[i + 1], t_re);
        rx_half(f0[i + 1 + qn], t_im);
        rx_mul_ufrac(t0, u_re, s_im);
        rx_mul_ufrac(t1, u_im, s_re);
        rx_mul_ufrac(t2, u_re, s_re);
        rx_mul_ufrac(t3, u_im, s_im);
        rx_sub(u_re, t1, t0);
        rx_add(u_im, t2, t3);
        rx_neg(u_im, u_im);
        rx_half(f1[i + 1], u_re);
        rx_half(f1[i + 1 + qn], u_im);
    }
}

static inline void restore(rx out, const rx left, const rx correction, unsigned add)
{
    if (add)
        rx_add(out, left, correction);
    else
        rx_sub(out, left, correction);
}

static inline __attribute__((always_inline)) void
merge_corrected_body(unsigned level, rx *out, const rx *left, const rx *right, unsigned add)
{
    size_t hn = (size_t)1 << (level - 1), qn = hn / 2;
    if (level == 2) {
        rx a, b, x, y;
        restore(a, left[0], out[0], add);
        restore(b, left[1], out[1], add);
        rx_sub(x, right[0], right[1]);
        rx_add(y, right[0], right[1]);
        rx_mul_ufrac(x, x, UINT64_C(13043817825332782212));
        rx_mul_ufrac(y, y, UINT64_C(13043817825332782212));
        rx_add(out[0], a, x);
        rx_sub(out[1], a, x);
        rx_add(out[2], b, y);
        rx_sub(out[3], b, y);
        return;
    }
    for (size_t i = 0; i < qn; i += 2) {
        uint64_t c = x_SIN[hn - 1 - i / 2], d = x_SIN[qn + i / 2];
        rx b, p, q, x;
        restore(b, left[i + qn], out[i + qn], add);
        rx_mul_ufrac(p, right[i], d);
        rx_mul_ufrac(q, right[i + qn], c);
        rx_add(x, p, q);
        rx_add(out[hn + 2 * i], b, x);
        rx_sub(out[hn + 2 * i + 1], b, x);

        restore(b, left[i + 1 + qn], out[i + 1 + qn], add);
        rx_mul_ufrac(p, right[i + 1], c);
        rx_mul_ufrac(q, right[i + 1 + qn], d);
        rx_sub(x, p, q);
        rx_add(out[hn + 2 * i + 2], b, x);
        rx_sub(out[hn + 2 * i + 3], b, x);
    }
    for (size_t k = qn; k; k -= 2) {
        size_t i = k - 2;
        uint64_t c = x_SIN[hn - 1 - i / 2], d = x_SIN[qn + i / 2];
        rx a, b, p, q, x;
        restore(a, left[i], out[i], add);
        restore(b, left[i + 1], out[i + 1], add);
        rx_mul_ufrac(p, right[i], c);
        rx_mul_ufrac(q, right[i + qn], d);
        rx_sub(x, p, q);
        rx_add(out[2 * i], a, x);
        rx_sub(out[2 * i + 1], a, x);

        rx_mul_ufrac(p, right[i + 1], d);
        rx_mul_ufrac(q, right[i + 1 + qn], c);
        rx_add(x, p, q);
        rx_sub(out[2 * i + 2], b, x);
        rx_add(out[2 * i + 3], b, x);
    }
}

/* Above level 2 these run as calls. At level 2 the bodies are inlined with
 * constant sizes into walk_bottom. */
static __attribute__((noinline)) void correct(rx *out, const rx *a, const uint8_t *gamma, size_t h)
{
    correct_body(out, a, gamma, h);
}
static __attribute__((noinline)) void split_into(unsigned logn, const rx *f, rx *f0, rx *f1)
{
    split_into_body(logn, f, f0, f1);
}
/* A copy for each public branch direction, so the direction test leaves the loop. */
static __attribute__((noinline)) void merge_add(unsigned level, rx *out, const rx *left, const rx *right)
{
    merge_corrected_body(level, out, left, right, 1);
}
static __attribute__((noinline)) void merge_sub(unsigned level, rx *out, const rx *left, const rx *right)
{
    merge_corrected_body(level, out, left, right, 0);
}
static inline void merge_corrected(unsigned level, rx *out, const rx *left, const rx *right, unsigned add)
{
    if (add) merge_add(level, out, left, right);
    else merge_sub(level, out, left, right);
}

/* Both children are leaves here. Calling them directly removes a stack frame
 * at the deepest point and keeps the right-before-left sampling order. */
static __attribute__((noinline)) void walk_bottom(struct walk_state *st, unsigned node, rx *t, rx *work)
{
    const unsigned level = 2;
    unsigned path_depth=st->key->logn-level;
    unsigned zero=st->right_tree && node==((1u<<path_depth)-1);
    unsigned need_output=st->right_tree || node!=0;
    /* The node position is public: reverse its logn-2 bits. */
    unsigned base=0;
    for (unsigned b=0;b<st->key->logn-2;b++) base=(base<<1)|((node>>b)&1);
    size_t half = (size_t)1 << (level - 1);
    rx *left = work, *right = work + half;
    if (zero) memset(left, 0, half * sizeof(rx));
    else {
        split_into_body(level, t, left, right);
    }
    leaf(st, right, zero, base + (1u<<(st->key->logn-2)));
    unsigned depth = st->key->logn - level;
    unsigned pos = st->right_tree ? (1u << depth) - 1 - node : node;
    size_t start = ((size_t)depth << (st->key->logn - 2)) + pos * (half / 2);
    correct_body(t, right, st->key->nodes + FALCON_WORD_BYTES * start, half/2);
    for (size_t i = 0; i < half; i++) {
        if (st->right_tree) rx_sub(left[i], left[i], t[i]);
        else rx_add(left[i], left[i], t[i]);
    }
    leaf(st, left, 0, base);
    if (need_output) {
        merge_corrected_body(level,t,left,right,st->right_tree);
    }
}

static void walk(struct walk_state *st, unsigned level, unsigned node, rx *t, rx *work)
{
    unsigned path_depth=st->key->logn-level;
    unsigned zero=st->right_tree && node==((1u<<path_depth)-1);
    unsigned need_output=st->right_tree || node!=0;
    if (level == 2) {
        walk_bottom(st, node, t, work);
        return;
    }
    size_t half = (size_t)1 << (level - 1);
    rx *left = work, *right = work + half, *child_work = t + half;
    if (zero) memset(left, 0, half * sizeof(rx));
    else {
        split_into(level, t, left, right);
    }
    walk(st, level-1, 2*node+1, right, child_work);
    unsigned depth = st->key->logn - level;
    unsigned pos = st->right_tree ? (1u << depth) - 1 - node : node;
    size_t start = ((size_t)depth << (st->key->logn - 2)) + pos * (half / 2);
    correct(t, right, st->key->nodes + FALCON_WORD_BYTES * start, half/2);
    for (size_t i = 0; i < half; i++) {
        if (st->right_tree) rx_sub(left[i], left[i], t[i]);
        else rx_add(left[i], left[i], t[i]);
    }
    walk(st, level-1, 2*node, left, child_work);
    if (need_output) {
        merge_corrected(level,t,left,right,st->right_tree);
    }
}

static int sample_pair(const falcon_signing_key *k, uint16_t *z0, uint16_t *z1, const uint16_t *c0,
                       rx *tree, shake_context *stream)
{
    unsigned n = 1u << k->logn, h = n / 2;
    /* The right walk produces z1; z0 is first needed by the left walk. */
    struct walk_state st = {k, stream, (int16_t *)z1, z0, h, 1, 0};
    walk(&st, k->logn, 0, tree, tree+n);
    for (unsigned i = 0; i < h; i++) {
        rx c, d;
        read_root(c, k->root + FALCON_ROOT_CELL_BYTES * i);
        read_root(d, k->root + FALCON_ROOT_CELL_BYTES * (i + h));
        RXC_MUL(tree[i], tree[i+h], tree[i], tree[i+h], c, d);
    }
    memcpy(z0, c0, n * sizeof *z0);
    /* At the root of the left walk, the first half of tree is dead during
     * each child call. The split has been copied into work before the right
     * child. Before the left child, the correction has been consumed and the
     * root requests no merge. Child scratch starts at tree + n/2. */
    st.scratch = tree;
    st.z = (int16_t *)z0; st.right_tree = 0; st.cursor = h;
    walk(&st, k->logn, 0, tree, tree+n);
    return !st.bad_center;
}

/* The signing decision: every coefficient of s0 and s1 is at most 840 in
 * magnitude, the squared norm is within the bound and the encoding of s1
 * fits (digits, the sum of |s1[i]| >> 7, within the encoding length limit). The sums are
 * 32-bit: if every magnitude is at most 840 the squared norm is at most
 * 2n * 840^2 < 2^32 and its sum is exact; otherwise the top bit of over is
 * set and the result is 0 whatever the sum. An int loop counter helps
 * the compiler vectorize this check. */
static int candidate_ok(unsigned logn, const int16_t *s0, const int16_t *s1)
{
    const int n = 1 << logn;
    uint32_t norm = 0, over = 0, digits = 0;
    for (int i = 0; i < n; i++) {
        const int32_t a = s0[i], b = s1[i];
        const uint32_t ma = (uint32_t)((a ^ (a >> 31)) - (a >> 31));
        const uint32_t mb = (uint32_t)((b ^ (b >> 31)) - (b >> 31));
        norm += ma * ma + mb * mb;
        over |= (840u - ma) | (840u - mb);
        digits += mb >> 7;
    }
    return (int)(((over >> 31) ^ 1u) & (unsigned)(norm <= (logn == 9 ? 34034726u : 70265242u))
                 & (unsigned)(digits <= (logn == 9 ? 392u : 696u)));
}

/* The label of attempt j in unsigned LEB128: seven bits per byte, low group
 * first, the high bit set on every byte but the last (at most ten bytes).
 * Attempts below 128 use the byte j, so attempt 0 reads SHAKE256(seed || 0x00).
 * The index is public, as is the attempt count. */
static size_t attempt_label(uint8_t label[10], uint64_t attempt)
{
    size_t len = 0;
    while (attempt >= 0x80) {
        label[len++] = (uint8_t)(attempt | 0x80);
        attempt >>= 7;
    }
    label[len++] = (uint8_t)attempt;
    return len;
}

/* Signing workspace of 34n bytes: the tree (2n words), z0, z1, the target
 * and the two centers. */
struct sign_work {
    rx *tree;
    uint16_t *z0, *z1, *target, *c0, *c1;
};

/* Attempt `attempt` of the Falcon+ retry rule: the salt and then the sampler
 * bytes come from SHAKE256(seed || label(attempt)); the target and both
 * centers are recomputed from that salt. Returns 1 for an accepted candidate
 * (z1 holds s1 and salt the salt), 0 for a rejected one and -1 if a center
 * leaves the integer range. */
static int sign_attempt(const falcon_signing_key *k, const uint8_t seed[40], const uint8_t mu[64],
                        uint64_t attempt, uint8_t salt[40], shake_context *stream,
                        const struct sign_work *w)
{
    unsigned l = k->logn;
    size_t n = (size_t)1 << l;
    uint16_t *z0 = w->z0, *z1 = w->z1, *target = w->target, *c0 = w->c0, *c1 = w->c1;
    uint16_t *a = (uint16_t *)w->tree, *b = a + n;
    const int8_t *f = (const int8_t *)(k->h + 2*n), *F = f + n;
    /* The attempt start of Pornin's sign_core_expkey (sign_ext.c): SHAKE256
     * of the seed and a one-byte counter, the 40-byte salt, the target and
     * its transform. Our label is LEB128(attempt): below 128 it is that one
     * byte; from 128 on the first byte holds the low seven bits with the
     * high bit set, followed by LEB128(attempt >> 7). */
    const uint8_t counter = (uint8_t)(attempt < 0x80 ? attempt : (attempt & 0x7f) | 0x80);
    shake_init(stream, 256);
    shake_inject(stream, seed, 40);
    shake_inject(stream, &counter, 1);
    if (attempt >= 0x80) {
        uint8_t rest[10];
        shake_inject(stream, rest, attempt_label(rest, attempt >> 7));
    }
    shake_flip(stream);
    shake_extract(stream, salt, 40);
    hash_to_point(l, salt, mu, 0, target);
    mqpoly_ext_to_int(l, target);
    mqpoly_int_to_ntt(l, target);
    for (unsigned v = 0; v < 2; v++) {
        uint16_t *c = v ? c1 : c0;
        mqpoly_small_to_int(l, v ? f : F, c);
        if (!v) mqpoly_neg(l, c);
        mqpoly_int_to_ntt(l, c);
        mqpoly_mul_ntt(l, c, target); mqpoly_ntt_to_int(l, c); mqpoly_int_to_signed(l, c);
    }
    memcpy(z1, c1, 2*n);
    if (!sample_pair(k, z0, z1, c0, w->tree, stream)) return -1;
    /* As Pornin's cf and ncF, the centers are converted in place: they are
     * not read again in this attempt. */
    for (unsigned v = 0; v < 2; v++) {
        uint16_t *z = v ? z1 : z0, *c = v ? c1 : c0, *t = v ? b : a;
        mq2poly_signed_to_mod(l, c); mq2poly_mulconst(l, c, MQ2_IQ);
        mq2poly_signed_to_mod(l, z); mq2poly_sub(l, z, c); mq2poly_NTT(l, z);
        mq2poly_small_to_mod(l, v ? F : f, t);
        mq2poly_NTT(l, t);
        mq2poly_mul_ntt(l, z, t);
    }
    mq2poly_add(l, z1, z0); mq2poly_iNTT(l, z1); mq2poly_mod_to_signed(l, z1);
    memcpy(z0, z1, 2*n); mqpoly_signed_to_int(l, z0); mqpoly_int_to_ntt(l, z0);
#if defined(__BYTE_ORDER__) && __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
    memcpy(a, k->h, 2*n);   /* the expanded key stores h little-endian */
#else
    for (size_t i = 0; i < n; i++) a[i] = k->h[2*i] | (uint16_t)k->h[2*i+1] << 8;
#endif
    mqpoly_mul_ntt(l, z0, a); mqpoly_sub(l, z0, target);
    mqpoly_ntt_to_int(l, z0); mqpoly_int_to_signed(l, z0);
    return candidate_ok(l, (int16_t *)z0, (int16_t *)z1);
}

/* Bytes of signing workspace: 34n bytes (the layout of struct sign_work)
 * plus 31 for the alignment of tmp to 32 bytes, as in Pornin's signer. */
size_t falcon_sign_tmp_size(unsigned logn)
{
    return falcon_logn_valid(logn) ? ((size_t)34 << logn) + 31 : 0;
}

/* Signing from attempt `first` (0 for falcon_sign_tmp) with the caller's
 * workspace tmp. The attempt index is a checked 64-bit counter, as in the
 * Rust signer: after attempt 2^64-1 there is no next index, so that attempt
 * fails even with an accepted candidate. There is no other attempt limit.
 * Each attempt writes its salt to sig+1; the accepted candidate is encoded
 * into sig+41. If signing fails after the arguments are accepted, the first
 * outlen bytes of sig are cleared. */
static size_t sign_from(const falcon_signing_key *k, const void *ctx, size_t ctx_len,
                        const void *msg, size_t msg_len, const uint8_t entropy[40],
                        uint8_t *sig, size_t sig_len, uint64_t first, void *tmp, size_t tmp_len)
{
    if (!k || !entropy || !sig || !tmp || (!ctx && ctx_len) || (!msg && msg_len) ||
        ctx_len > 255 || sig_len < FNDSA_SIGNATURE_SIZE(k->logn) ||
        tmp_len < falcon_sign_tmp_size(k->logn)) return 0;
    unsigned l = k->logn;
    size_t n = (size_t)1 << l, outlen = FNDSA_SIGNATURE_SIZE(l);
    uint8_t mu[64], seed[40];
    shake_context stream;
    if (!fndsa_compute_mu(mu, k->hashes, ctx, ctx_len, FNDSA_HASH_ID_RAW, msg, msg_len))
        return 0;
    derive_hedged_seed(&stream, seed, k, mu, entropy);
    size_t work_size = n * (2 * sizeof(rx) + 5 * sizeof(uint16_t));
    rx *tree = (rx *)(((uintptr_t)tmp + 31) & ~(uintptr_t)31);
    struct sign_work w;
    w.tree = tree;
    w.z0 = (uint16_t *)(tree + 2*n); w.z1 = w.z0 + n;
    w.target = w.z1 + n; w.c0 = w.target + n; w.c1 = w.c0 + n;
    size_t written = 0;
    for (uint64_t attempt = first;; attempt++) {
        int accepted = sign_attempt(k, seed, mu, attempt, sig + 1, &stream, &w);
        if (accepted < 0 || attempt == UINT64_MAX) break;
        if (!accepted) continue;
        /* The fixed gate of candidate_ok guarantees space for the encoder. */
        if (comp_encode(l, (int16_t *)w.z1, sig + 41, outlen - 41)) {
            sig[0] = (uint8_t)(0x30 + l);
            written = outlen;
        }
        break;
    }
    if (!written) memset(sig, 0, outlen);
    q64_erase(tree, work_size); q64_erase(&stream, sizeof stream); q64_erase(seed, sizeof seed);
    return written;
}

size_t falcon_sign_tmp(const falcon_signing_key *k, const void *ctx, size_t ctx_len,
                       const void *msg, size_t msg_len, const uint8_t entropy[40],
                       uint8_t *sig, size_t sig_len, void *tmp, size_t tmp_len)
{
    return sign_from(k, ctx, ctx_len, msg, msg_len, entropy, sig, sig_len, 0, tmp, tmp_len);
}

size_t falcon_sign(const falcon_signing_key *k, const void *ctx, size_t ctx_len,
                   const void *msg, size_t msg_len, const uint8_t entropy[40],
                   uint8_t *sig, size_t sig_len)
{
    if (!k) return 0;
    size_t tmp_len = falcon_sign_tmp_size(k->logn);
    void *tmp = malloc(tmp_len);
    if (!tmp) return 0;
    size_t written = falcon_sign_tmp(k, ctx, ctx_len, msg, msg_len, entropy, sig, sig_len, tmp, tmp_len);
    free(tmp);
    return written;
}

size_t falcon_sign_prepared(const uint8_t *p, size_t len, const void *ctx, size_t ctx_len,
                            const void *msg, size_t msg_len, const uint8_t entropy[40],
                            uint8_t *sig, size_t sig_len)
{
    falcon_signing_key *k = falcon_signing_key_new(p, len);
    if (!k) return 0;
    size_t n = falcon_sign(k, ctx, ctx_len, msg, msg_len, entropy, sig, sig_len);
    falcon_signing_key_free(k);
    return n;
}
