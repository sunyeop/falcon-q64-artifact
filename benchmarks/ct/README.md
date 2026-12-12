# Constant-time traces with Memcheck

`ct.py` (or `ct.sh`, which calls it) traces the main C library under Valgrind's Memcheck and classifies every report by call site.

```sh
bash benchmarks/ct/ct.sh OUTDIR [--rounds 8]     # OUTDIR outside the repository; needs gcc, clang-18 and valgrind
```

**Builds.** GCC and Clang 18, each in the portable (`SIMD=0`: `-march=x86-64` without auto-vectorization or SIMD paths) and AVX2 (`SIMD=auto`: `-march=x86-64-v3` with them) profile, with the library flags of the timing profiles (`benchmarks/table1/measure.py`; for GCC, which the timing runs do not use, `-fno-tree-vectorize -fno-tree-slp-vectorize` in the portable profile) plus `-g` for source lines. The trace drivers link the static library. Two further builds (GCC portable, Clang AVX2) work on a copy whose squared-norm bounds are lowered to 28100000 and 58100000 (test only), so that about half of the candidates are rejected and restarted attempts are traced. A missing compiler or Valgrind is an error. As in the timing runs, the script refuses uncommitted code, builds from a `git archive` export of the pinned commit and records the manifest.

**Traces.**

* `ct_sign.c`: for each of the 16 test keys, the key is expanded and opened, then the expanded key (all bytes after the header byte) is marked undefined, and 8 messages are signed with the 40 entropy bytes marked undefined before each signature. Opening runs before the key is marked secret, so this trace does not cover it. Each signature is marked defined, accepted by the c-fn-dsa verifier and saved.
* `ct_expand.c` (normal builds): the encoded f, g and F of each secret key are marked undefined (the header byte and the stored public-key hash are public); the key is expanded with the heap or with a caller buffer, and the expanded key, still undefined after its header byte, is opened. The same key with one bit of F flipped must be rejected by the expansion, and a valid expanded key with one leaf width set to zero must be refused when opened. The results (success or failure) are marked defined.

**Classification.** Each report is reduced to its kind, innermost source line, function and caller. Memcheck runs with `--leak-check=full`. Only uninitialised-condition reports can pass, plus uninitialised values in the encoder (`encoding`); any other kind (invalid read or write, invalid free, overlap, invalid jump, system-call parameter, leaks) is a memory-safety failure wherever it occurs, including an allowed call site. A passing report must belong to one of these classes:

| Trace | Class | Where | Why it is allowed |
|---|---|---|---|
| sign | `accept_retry` | `sign_from`, the acceptance tests of the attempt loop | a rejected attempt is discarded and the next one uses a fresh salt and pseudorandom stream; the accepted attempt is public through its salt |
| sign | `center_range` | `sign_attempt` and the return of `sample_pair` | the center range exception makes signing fail, which is public |
| sign | `encoder_result` | `sign_from`, the result of `comp_encode` | the encoding of the accepted candidate is published |
| sign | `encoding` | `fndsa_comp_encode` (c-fn-dsa) | encodes s1, which the signature publishes |
| sign | `hash_to_point` | `fndsa_hash_to_point` (c-fn-dsa) | hashes the salt, which the signature publishes |
| expand | `expansion_admission` | `falcon_prepare_q64`: the key checks, the spectrum and tree results | the expansion of an invalid key fails, which is public |
| expand | `tree_admission` | `q64_tree`: the range check of the Gram diagonal | a failure rejects the key |
| expand | `open_admission` | `falcon_signing_key_new`: the validity result | an invalid expanded key is refused, which is public |

The source lines of our classes come from anchors in the sources. A report outside these classes fails the run, as does a required class (`accept_retry`, `center_range`, `encoding`, `hash_to_point` for signing; `expansion_admission`, `open_admission` for expansion) that a trace never reaches, different outputs of the normal builds, or a retry build in which no attempt was rejected. The leaf sampler, the tree traversal and the reads of the expanded key must produce no report. The data-dependent branches of rejected attempts concern data that is discarded; the public bytes of an accepted signature are a separate matter, covered by the classes `encoding` and `hash_to_point`.

**Output.** `report.txt` (the classified sites per build and trace), `summary.json` (classes, builds with flags and the SHA-256 of every object, archive and driver, the classified sites with the XML hashes, output hashes and the manifest) and, per build, the raw XML, the signatures and the expanded keys.

**Scope.** Memcheck follows data dependencies in the executed binary. It does not model timing variations from instruction latencies, caches or speculation. The traces cover the main C library only: not the Rust crate and not the Pornin+SamplerZAC adapter of the benchmarks.
