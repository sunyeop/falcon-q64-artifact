"""Pornin+SamplerZAC (H): Pornin's signer with our SamplerZAC leaf.

Applied to a `git archive` export of Pornin's c-fn-dsa-fx32.64 at the pinned
revision. Each replaced text must occur once in its file. Three changes:

1. sign_inner.h, sampler_state: an attempt-local block workspace of 896 bytes
   (FALCON_GROUP_SCRATCH_BYTES, checked by a static assertion) after the
   existing members. No global buffer and no allocation.
2. sign_sampler.c, before x_ffsamp_expkey_fft_deepest: the paired adapter
   samplerzac_pair. At slot 0 of a 64-pair block it reads the next 376 bytes of
   the attempt's SHAKE stream into the workspace and decodes them
   (q64_decode_block); it projects the stored 96-bit isigma (Pornin's leaf
   value 1/sigma) on [V-, V+] without branches, and draws both offsets with q64_draw_pair from
   the slot (~off) & 63, as our signer does. The result is floor(t_i) + offset.
3. x_ffsamp_expkey_fft_deepest: the two x_sampler_next calls become one
   samplerzac_pair call. The second center is formed before the first result
   is stored (they use different dz and tmp elements); the stores and the
   residuals are Pornin's.

Centers, residuals, divisions, FFT, rx_mul, NTT, key expansion and the retry
loop stay Pornin's. The leaf object linked with the patched units is the
direct_leaf_group.o that our library build produced. With -DHYBRID_DIAG the
adapter also counts pairs, block refills and isigma projections and records
the ranges of floor(t_i) and of the results. apply_diagnostics adds, for a
separate non-timed diagnostic tree only, trace hooks, the forced rejection
of attempt 0 and a test entry (see hybrid_diag.c and hybrid_check.py).
"""
import hashlib
import sys
from pathlib import Path

HEADER_OLD = "\tunsigned logn;       /* top-level degree */\n} sampler_state;"
HEADER_NEW = ("\tunsigned logn;       /* top-level degree */\n"
              "\t_Alignas(32) uint8_t group[896];  /* SamplerZAC block (FALCON_GROUP_SCRATCH_BYTES) */\n"
              "} sampler_state;")

ADAPTER = r'''
#include "direct_leaf.h"
#include "params.h"
_Static_assert(sizeof(((sampler_state *)0)->group) == FALCON_GROUP_SCRATCH_BYTES, "group size");
#if defined(HYBRID_DIAG)
unsigned long long hyb_pairs, hyb_refills, hyb_projected;
int64_t hyb_center_min = INT64_MAX, hyb_center_max = INT64_MIN;
int64_t hyb_z_min = INT64_MAX, hyb_z_max = INT64_MIN;
static void hyb_range(int64_t x, int64_t *lo, int64_t *hi)
{
	if (x < *lo) *lo = x;
	if (x > *hi) *hi = x;
}
#endif

static inline uint64_t
hyb_select(uint64_t bit, uint64_t yes, uint64_t no)
{
	uint64_t m = 0 - bit;
#if defined(__GNUC__)
	__asm__("" : "+r"(m));
#endif
	return no ^ ((yes ^ no) & m);
}

/* SamplerZAC on two completed centers with the same stored isigma. */
static inline void
samplerzac_pair(sampler_state *ss, const rx t0, const rx t1, const rx leaf,
	int32_t *z0, int32_t *z1)
{
	unsigned slot = (~ss->off) & 63u;
	if (slot == 0) {
		shake_extract(&ss->pc, ss->group, FALCON_GROUP_RANDOM_BYTES);
		memset(ss->group + FALCON_GROUP_RANDOM_BYTES, 0,
			FALCON_GROUP_CELL_OFFSET - FALCON_GROUP_RANDOM_BYTES);
		q64_decode_block(ss->group, ss->logn);
#if defined(HYBRID_DIAG)
		hyb_refills ++;
#endif
	}
	/* Projection of the 96-bit isigma on [V-, V+]. */
	uint64_t lo = falcon_isigma_min(ss->logn), hi = falcon_isigma_max(ss->logn);
	int32_t top = rx_floor(leaf);
	uint64_t v = rx_ufrac(leaf);
#if defined(HYBRID_DIAG)
	hyb_pairs ++;
	hyb_projected += top != 0 || v < lo || v > hi;
#endif
	v = hyb_select(v < lo, lo, v);
	v = hyb_select(v > hi, hi, v);
	v = hyb_select((uint64_t)(top > 0), hi, v);
	v = hyb_select((uint64_t)(top < 0), lo, v);
	uint64_t frac[2] = { rx_ufrac(t0), rx_ufrac(t1) };
	int32_t off[2];
	q64_draw_pair(v, frac, off, ss->group, slot);
	*z0 = (int32_t)((int64_t)rx_floor(t0) + off[0]);
	*z1 = (int32_t)((int64_t)rx_floor(t1) + off[1]);
#if defined(HYBRID_DIAG)
	hyb_range(rx_floor(t0), &hyb_center_min, &hyb_center_max);
	hyb_range(rx_floor(t1), &hyb_center_min, &hyb_center_max);
	hyb_range(*z0, &hyb_z_min, &hyb_z_max);
	hyb_range(*z1, &hyb_z_min, &hyb_z_max);
#endif
}
'''

DEEPEST = "static void\nx_ffsamp_expkey_fft_deepest("

LEAF_OLD = """	rx rz;
	rx t0;
	rx_of32(t0, ss->dz[j]);
	rx_mul(t0, t0, RX_IQ);
	rx_add(t0, t0, tmp[0]);
	int32_t z0 = x_sampler_next(ss, t0, leaf);
	ss->dz[j] = (int16_t)z0;
	rx_of32(rz, z0);
	rx_sub(tmp[0], t0, rz);

	rx t1;
	rx_of32(t1, ss->dz[j2]);
	rx_mul(t1, t1, RX_IQ);
	rx_add(t1, t1, tmp[1]);
	int32_t z1 = x_sampler_next(ss, t1, leaf);
	ss->dz[j2] = (int16_t)z1;
	rx_of32(rz, z1);
	rx_sub(tmp[1], t1, rz);
}"""

LEAF_NEW = """	rx rz;
	rx t0;
	rx_of32(t0, ss->dz[j]);
	rx_mul(t0, t0, RX_IQ);
	rx_add(t0, t0, tmp[0]);
	rx t1;
	rx_of32(t1, ss->dz[j2]);
	rx_mul(t1, t1, RX_IQ);
	rx_add(t1, t1, tmp[1]);
	int32_t z0, z1;
	samplerzac_pair(ss, t0, t1, leaf, &z0, &z1);
	ss->dz[j] = (int16_t)z0;
	rx_of32(rz, z0);
	rx_sub(tmp[0], t0, rz);

	ss->dz[j2] = (int16_t)z1;
	rx_of32(rz, z1);
	rx_sub(tmp[1], t1, rz);
}"""

REPLACEMENTS = [
    ("sign_inner.h", HEADER_OLD, HEADER_NEW),
    ("sign_sampler.c", DEEPEST, ADAPTER + "\n" + DEEPEST),
    ("sign_sampler.c", LEAF_OLD, LEAF_NEW),
]


# Non-timed diagnostic tree only (apply_diagnostics, after apply): trace hooks
# that the diagnostic driver hybrid_diag.c defines, the forced rejection of
# attempt 0, and an exported wrapper of the adapter for synthetic inputs.
# Timing builds never contain these hunks.
DIAG_DECLS = """#include "direct_leaf.h"
void hyb_trace_block(const uint8_t *raw);
void hyb_trace_pair(unsigned slot, const uint32_t *t0, const uint32_t *t1, const uint32_t *leaf,
	int64_t w0, int64_t w1, const uint8_t *group);
"""
DIAG_WRAPPER = """/* Diagnostic entry: the adapter on caller-provided state. */
void
hyb_pair_test(sampler_state *ss, const rx t0, const rx t1, const rx leaf,
	int32_t *z0, int32_t *z1)
{
	samplerzac_pair(ss, t0, t1, leaf, z0, z1);
}

"""
DIAG_REPLACEMENTS = [
    ("sign_sampler.c", '#include "direct_leaf.h"\n', DIAG_DECLS),
    ("sign_sampler.c", "\t\tq64_decode_block(ss->group, ss->logn);\n",
     "\t\thyb_trace_block(ss->group);\n\t\tq64_decode_block(ss->group, ss->logn);\n"),
    ("sign_sampler.c", "\t*z1 = (int32_t)((int64_t)rx_floor(t1) + off[1]);\n",
     "\t*z1 = (int32_t)((int64_t)rx_floor(t1) + off[1]);\n"
     "\thyb_trace_pair(slot, t0, t1, leaf, (int64_t)rx_floor(t0) + off[0],\n"
     "\t\t(int64_t)rx_floor(t1) + off[1], ss->group);\n"),
    ("sign_sampler.c", DEEPEST, DIAG_WRAPPER + DEEPEST),
    ("sign_ext.c", '#include "sign_inner.h"\n',
     '#include "sign_inner.h"\nvoid hyb_trace_attempt(unsigned counter, const uint8_t *nonce);\nextern int hyb_reject_first;\n'),
    ("sign_ext.c", "\t\tshake_extract(&ss.pc, sig + 1, 40);\n",
     "\t\tshake_extract(&ss.pc, sig + 1, 40);\n\t\thyb_trace_attempt(counter, sig + 1);\n"),
    ("sign_ext.c", "\t\tif (!mqpoly_sqnorm_is_acceptable(logn, sqn)) {\n",
     "\t\tif (hyb_reject_first && counter == 0) {\n\t\t\tcontinue;\n\t\t}\n"
     "\t\tif (!mqpoly_sqnorm_is_acceptable(logn, sqn)) {\n"),
]


def apply_diagnostics(tree):
    """Add the diagnostic hunks to a tree already patched by apply()."""
    tree = Path(tree)
    for name, old, new in DIAG_REPLACEMENTS:
        replace(tree / name, old, new)
    return {name: hashlib.sha256((tree / name).read_bytes()).hexdigest()
            for name in sorted({n for n, _, _ in DIAG_REPLACEMENTS})}


def replace(path, old, new):
    text = path.read_text()
    if text.count(old) != 1:
        raise SystemExit(f"{path.name}: expected one occurrence, found {text.count(old)}")
    path.write_text(text.replace(old, new))


def apply(tree):
    """Patch the Pornin export `tree` in place; returns the SHA-256 of each
    changed file before and after."""
    tree = Path(tree)
    names = sorted({name for name, _, _ in REPLACEMENTS})
    before = {name: hashlib.sha256((tree / name).read_bytes()).hexdigest() for name in names}
    for name, old, new in REPLACEMENTS:
        replace(tree / name, old, new)
    after = {name: hashlib.sha256((tree / name).read_bytes()).hexdigest() for name in names}
    return dict(files={name: dict(before=before[name], after=after[name]) for name in names},
                patch_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: pornin_samplerzac.py PORNIN_EXPORT")
    print(apply(sys.argv[1]))
