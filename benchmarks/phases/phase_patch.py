"""Phase markers inserted into copies of the measured sources (phase.h).

Signing phases (Pornin's sign_ext.c for H, our sign_direct.c for O):
  S0  entry, arguments, mu, hedge seed, workspace (O: alignment of the
      caller's workspace); after the attempt loop, O clears the output if no
      signature was written and erases the used workspace, the SHAKE state
      and the seed. O allocates and releases nothing (falcon_sign_tmp).
  S1  attempt start: counter byte (O: followed by the rest of LEB128(j) for
      j >= 128), SHAKE, salt into the signature, hash-to-point.
  S2  target and center preparation: the target's conversion and transform
      modulo q, and the products c*F and c*f modulo q.
  3   W = S3 + S4 + S5: the copies of the products, both tree walks with
      their leaf sampling, and the root multiplication between them.
  S6  the signature polynomial modulo q' and s0 modulo q.
  S7  norm test and acceptance; for an accepted attempt also the encoding
      and the header (H: comp_encode in the loop; O: candidate_ok, then
      comp_encode directly into the signature in sign_from, no copy).
Expansion phases (Pornin's expand_skey for P; our falcon_prepare_q64_tmp and
falcon_prepare_q64 for O):
  E0  entry, checks, header and buffers, the stored public-key hash and the
      hash of f and g (O: written directly into the output, the transform
      block taken from the caller's workspace; after the tree only the return, with no
      staging copy and no clearing of caller memory); for O also opening the
      signing context, which the driver closes.
  E1  decoding f, g, F, the norm test, h and G (P) or the lifted transforms
      with h (O, which also writes f and F into the output).
  E2  the Gram data, FFT and root (P: CRT, FFT, division; O: the word block,
      Gram and cross coefficients, real self-adjoint FFT of the Gram polynomial, complex Q64
      FFT of the cross polynomial, root division, root cells).
  E3  the tree (P: LDL levels and leaf normalization; O: q64_tree).
Both expansions re-enter E0 at the end (P: the return; O: cleanup and the
context open), so that they have the same number of marker transitions;
each transition costs a clock read. Each anchor must occur once in its file.
The drivers open nothing: the
first marker is at the API entry, and the drivers close the open phase right
after the call returns (and, for O expansion, after opening the context).
"""
import hashlib
from pathlib import Path

PORNIN = [
    ("sign_ext.c", '#include "sign_inner.h"\n', '#include "sign_inner.h"\n#include "phase.h"\n'),
    ("sign_ext.c", "expand_skey(int weak, const void *sign_key, size_t sign_key_len,\n\tvoid *ekey, size_t ekey_max_len)\n{\n",
     "expand_skey(int weak, const void *sign_key, size_t sign_key_len,\n\tvoid *ekey, size_t ekey_max_len)\n{\n\tPHASE_BEGIN(0);\n"),
    ("sign_ext.c", "\t/* t0 <- f mod q (NTT)\n", "\tPHASE(1);\n\t/* t0 <- f mod q (NTT)\n"),
    ("sign_ext.c", "\t/* t2 <- F*adj(f) + G*adj(g) mod q (normalized) */\n",
     "\tPHASE(2);\n\t/* t2 <- F*adj(f) + G*adj(g) mod q (normalized) */\n"),
    ("sign_ext.c", "\t/* Compute the inner node values.", "\tPHASE(3);\n\t/* Compute the inner node values."),
    ("sign_ext.c", "\treturn ekey;\n}\n", "\tPHASE(0);\n\treturn ekey;\n}\n"),
    ("sign_ext.c", "\tfor (uint8_t counter = 0; counter < 27; counter ++) {\n",
     "\tfor (uint8_t counter = 0; counter < 27; counter ++) {\n\t\tPHASE(1);\n"),
    ("sign_ext.c", "\t\tmqpoly_ext_to_int(logn, c);\n", "\t\tPHASE(2);\n\t\tmqpoly_ext_to_int(logn, c);\n"),
    ("sign_ext.c", "\t\t/* cf <- c*f mod q  (normalized) */\n", "\t\tPHASE(3);\n\t\t/* cf <- c*f mod q  (normalized) */\n"),
    ("sign_ext.c", "\t\tuint16_t *tmp0 = (uint16_t *)xt0;\n", "\t\tPHASE(6);\n\t\tuint16_t *tmp0 = (uint16_t *)xt0;\n"),
    ("sign_ext.c", "\t\tuint32_t sqn0 = mqpoly_sqnorm_binf_signed(\n", "\t\tPHASE(7);\n\t\tuint32_t sqn0 = mqpoly_sqnorm_binf_signed(\n"),
    ("sign_ext.c", "\t\t\tbreak;\n\t\t}\n\t}\n\treturn ret;\n}\n", "\t\t\tbreak;\n\t\t}\n\t}\n\tPHASE(0);\n\treturn ret;\n}\n"),
    ("sign_ext.c", "\tconst uint8_t *ekbuf = (const uint8_t *)exp_key;\n\tunsigned logn = *ekbuf ++;\n\tif (sig == NULL) {\n\t\treturn FNDSA_SIGNATURE_SIZE(logn);\n\t}\n\tif (max_sig_len < FNDSA_SIGNATURE_SIZE(logn)) {",
     "\tPHASE_BEGIN(0);\n\tconst uint8_t *ekbuf = (const uint8_t *)exp_key;\n\tunsigned logn = *ekbuf ++;\n\tif (sig == NULL) {\n\t\treturn FNDSA_SIGNATURE_SIZE(logn);\n\t}\n\tif (max_sig_len < FNDSA_SIGNATURE_SIZE(logn)) {"),
]

OURS = [
    ("src/sign_direct.c", '#include "prepare.h"\n#include <stdlib.h>\n', '#include "prepare.h"\n#include "phase.h"\n#include <stdlib.h>\n'),
    ("src/sign_direct.c", "                        const struct sign_work *w)\n{\n    unsigned l = k->logn;\n",
     "                        const struct sign_work *w)\n{\n    PHASE(1);\n    unsigned l = k->logn;\n"),
    ("src/sign_direct.c", "    mqpoly_ext_to_int(l, target);\n    mqpoly_int_to_ntt(l, target);\n",
     "    PHASE(2);\n    mqpoly_ext_to_int(l, target);\n    mqpoly_int_to_ntt(l, target);\n"),
    ("src/sign_direct.c", "    memcpy(z1, c1, 2*n);\n    if (!sample_pair(", "    PHASE(3);\n    memcpy(z1, c1, 2*n);\n    if (!sample_pair("),
    ("src/sign_direct.c", "    /* As Pornin's cf and ncF, the centers are converted in place: they are\n",
     "    PHASE(6);\n    /* As Pornin's cf and ncF, the centers are converted in place: they are\n"),
    ("src/sign_direct.c", "    return candidate_ok(l, (int16_t *)z0, (int16_t *)z1);\n",
     "    PHASE(7);\n    return candidate_ok(l, (int16_t *)z0, (int16_t *)z1);\n"),
    ("src/sign_direct.c", "{\n    if (!k || !entropy || !sig || !tmp || (!ctx && ctx_len) ||",
     "{\n    PHASE_BEGIN(0);\n    if (!k || !entropy || !sig || !tmp || (!ctx && ctx_len) ||"),
    ("src/sign_direct.c", "    if (!written) memset(sig, 0, outlen);\n    q64_erase(tree, work_size);",
     "    PHASE(0);\n    if (!written) memset(sig, 0, outlen);\n    q64_erase(tree, work_size);"),
    ("src/candidate_hybrid.c", '#include "candidate.h"\n#include "prepare.h"\n', '#include "candidate.h"\n#include "prepare.h"\n#include "phase.h"\n'),
    ("src/candidate_hybrid.c", "    bit_reader f_in = {sk + 1, 0, 0}, g_in = {sk + 1 + field, 0, 0};\n",
     "    PHASE(1);\n    bit_reader f_in = {sk + 1, 0, 0}, g_in = {sk + 1 + field, 0, 0};\n"),
    ("src/candidate_hybrid.c", "    words = q64_take(word_bytes);\n",
     "    PHASE(2);\n    words = q64_take(word_bytes);\n"),
    ("src/candidate_hybrid.c", "    uint8_t *leaf = key + leaf_offset(n);\n", "    PHASE(3);\n    uint8_t *leaf = key + leaf_offset(n);\n"),
    ("src/candidate_hybrid.c", "    result = 1;\n\ncleanup:", "    PHASE(0);\n    result = 1;\n\ncleanup:"),
    ("src/workspace.c", "    if (!tmp || !sk || !sk_len || (sk[0] != 89 && sk[0] != 90))\n        return 0;\n    const size_t need = falcon_prepare_q64_tmp_size",
     "    PHASE_BEGIN(0);\n    if (!tmp || !sk || !sk_len || (sk[0] != 89 && sk[0] != 90))\n        return 0;\n    const size_t need = falcon_prepare_q64_tmp_size"),
]


def apply(tree, replacements):
    """Insert the markers into the copy `tree`; returns the SHA-256 of each
    changed file after the change."""
    tree = Path(tree)
    for name, old, new in replacements:
        path = tree / name
        text = path.read_text()
        if text.count(old) != 1:
            raise SystemExit(f"{name}: expected one occurrence of a phase anchor, found {text.count(old)}")
        path.write_text(text.replace(old, new))
    return {name: hashlib.sha256((tree / name).read_bytes()).hexdigest()
            for name in sorted({n for n, _, _ in replacements})}
