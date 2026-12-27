# Fixed-Point Falcon

This repository accompanies the [preliminary version (PDF)](paper/falcon_preliminary.pdf) of *SamplerZAC: Fast Rejection-Free Leaf Sampling for Fixed-Point Falcon with Concrete Security*. Both signers evaluate one Gaussian weight per draw. The default sampler uses 376 bytes from SHAKE256 for 128 draws with a shared reserve. The [independent variant](implementation/README.md#choosing-a-sampler) uses 80 bits per draw.

The [Lean proofs for both samplers](lean-full/README.md) cover key expansion and signing in [Rust revision 359357a](https://github.com/sunyeop/falcon-q64-artifact/tree/359357a69fad44a0a7e29051f36094d3050b4636/implementation/rust). See the [final statements](lean-full/FalconQ64/Refine/FullStatement.lean) and [verification record](lean-full/notes/Verification.md). The [preliminary proofs](lean/README.md) and [numerical checks](checks/README.md) concern the earlier shared sampler.

The [archived signing times](results/campaign_20261213_d507414/SUMMARY.md) cover the C implementations. The [C and Rust benchmark](benchmarks/paired/README.md) times both sampler variants alongside Pornin's C signer with the same driver. The [validation tools](validation/README.md) compare expanded keys and signatures byte for byte.

| Question | Reproduce from the repository root |
|---|---|
| How do I check the preliminary numerical bounds? | Install `python -m pip install -r checks/requirements.txt` in a virtual environment and run `python checks/run.py`. For the generator alone use `python checks/run.py --only generator`. |
| Do the expanded keys and signatures match the recorded digests? | Run `make -C implementation/c test`, `make -C implementation/c test SIMD=auto` and `(cd implementation/rust && cargo test --release --locked)`. The C tests also verify each signature. |
| Which C and Rust outputs agree? | Run `python3 -B validation/check_implementations.py --sanitizers` on Linux. The [implementation checks](validation/README.md) compare expanded keys and signatures byte for byte across Rust and the portable and AVX2 C builds, then check the signatures with the public verifier. |
| Which statements does the Lean kernel check? | The [proof guide](lean-full/PAPER_AND_LEAN.md) links Theorems 1–5 to the Lean declarations. Follow the [build instructions](lean-full/README.md#tools) to reproduce the Rust translations and check both samplers. |
| How can I reproduce the signing and expansion results? | Run `bash benchmarks/table1/run.sh WORKDIR` on x86-64 Linux with a clean checkout and a work directory outside the repository. The [protocol](benchmarks/table1/README.md) covers the baselines, build flags and checks. The [timing archive](results/campaign_20261213_d507414/SUMMARY.md) includes the data for Tables 2 and 4 of the preliminary paper. |
| What does a full-width acceptance test cost in the published SamplerZ? | See [the SamplerZ measurement](benchmarks/samplerz_fullbyte/README.md). |
| Which operations of the C library depend on secret data? | Run `bash benchmarks/ct/ct.sh OUTDIR` on Linux with Valgrind, GCC and Clang 18; the [Memcheck traces](benchmarks/ct/README.md) classify every reported operation of signing, key expansion and key opening. |

The test keys in `implementation/keys` are public fixtures. The signature tests use the raw-message encoding and verifier of Pornin's fixed-point FN-DSA revision `10e9c031`.

## Contents

* `implementation/`: the C library and the Rust crate. Key expansion computes h, G and the determinant check from transforms modulo q², recovers the integer Gram and cross polynomials, evaluates the Gram polynomial with Pornin's real self-adjoint FFT (each public constant product corrected by a 32-bit tail) and the cross polynomial with a complex Q64 FFT, and obtains the root components with Pornin's normalized Newton reciprocal, shared by the two components of a slot. Expansion and signing take caller-provided working memory (C `falcon_prepare_q64_tmp` and `falcon_sign_tmp`, Rust `ExpandWorkspace` and `SignWorkspace`) and write directly into the caller's output. The C and Rust code follow the same formulas in the same order; [implementation/README.md](implementation/README.md) describes both.
* [`lean-full/`](lean-full/README.md) contains the Charon/Aeneas translations and Lean proofs for both Rust samplers. The SHAKE256 interface has explicit external contracts. The C implementation and the Rust compiler are outside the proof.
* [`lean/`](lean/README.md) preserves the preliminary proofs. To reproduce that translation, run `bash lean/scripts/extract.sh` in a checkout of [bc57a00](https://github.com/sunyeop/falcon-q64-artifact/tree/bc57a000b76b683ef68bffb1979d2eadba8cfcd0).
* `checks/`: the numerical certificates (Python with python-flint) for the generator, the sampler constants, the key-expansion error bounds and the loss bound.
* `validation/`: byte-for-byte comparisons of C and Rust, the constant tables and the word-level oracle of the key-expansion arithmetic.
* [Benchmarks](benchmarks/README.md) for key expansion, signing, individual phases, the full-width SamplerZ test and Memcheck traces.
* [December 13 timing data](results/campaign_20261213_d507414/SUMMARY.md) for the C implementation at `d507414`. The [earlier run](results/campaign_20261213/SUMMARY.md) includes the separate full-width comparison and the 16-key hybrid replay. The [December 9 archive](results/campaign_20261209/SUMMARY.md) includes Memcheck traces and C–Rust checks.

## Current Rust translation

Use Python 3.10 or later and the [pinned Charon, Aeneas and Lean tools](lean-full/README.md#tools).
From the repository root, select a sampler and a new output directory.

```sh
bash validation/extract_current.sh shared ../lean-shared
bash validation/extract_current.sh independent80 ../lean-independent80
```

To compile the generated definitions, append `--compile` inside the prepared
Aeneas Lean backend environment (`lake env`). Each extraction checks that
the split modules reproduce the generated functions. Compilation uses the
archived external models and reports the axioms of the three recursive
functions in `recursion.log`. It fails if any depends on `sorryAx`.

To compare the generated code with both verified translations, follow the [extraction and build instructions](lean-full/README.md#verify-both-extractions-and-builds).

## Security bound

### Both Rust samplers

[Theorem 5](lean-full/README.md#main-statements) covers up to $2^{64}$ adaptive signing queries with the retry count of each completed call revealed. Under the [stated assumptions](lean-full/README.md#trust-and-scope), including fresh independent uniform bytes per attempt, the loss relative to the ideal signer is at most 0.198 bits for Falcon-512 and 0.560 bits for Falcon-1024 at ideal forgery bounds of $2^{-128}$ and $2^{-256}$, respectively. For the deployed SHAKE stream, the forgery probability bound includes a separate distinguishing advantage.

### Preliminary version

Theorem 2 of the [preliminary paper](paper/falcon_preliminary.pdf) covers up to $2^{64}$ adaptive **signing queries**. A call can take several attempts. In the theorem, the adversary observes the retry count for each query, including failed calls. The C and Rust APIs return no retry count. The theorem assumes independent uniform attempt streams and a PRF advantage of at most $2^{-16}$ for the specified test of the salted hash, along with the key, arithmetic and hash-termination conditions in the paper.

For ideal forgery bounds of $2^{-128}$ for Falcon-512 and $2^{-256}$ for Falcon-1024, the additional loss is at most 0.171 and 0.448 bits, respectively. The [Lean proofs](lean/README.md#signing-queries) include the retry estimate and the resulting query bound. The [Python checks](checks/samplerzac.md) reproduce the sampler estimates and a separate calculation for a fixed number of attempts.

The key expansion theorem assumes \(S\le16822,\ T\le16823\). Each degree has public lower and upper bounds on the stored reciprocal standard deviation (the isigma word of a leaf) and a public sampler scale (`implementation/c/src/params.h`, `implementation/rust/src/scalar.rs`). Both public implementations used for the timing comparison are pinned in the paper and in `benchmarks/table1/inputs.json`.

The generator-to-key-condition implication is proved in the appendix "Range and rounding bounds for key expansion" (subsection "Norm bounds for implementations of Falcon key generation") under its arithmetic assumptions. The Rust refinement theorem starts with correctly encoded, matching keys satisfying the key condition and proves successful expansion. Neither implementation recomputes the stored hash of the public key; the theorem's key condition includes it. The sampling laws assume independent uniform sampler bytes. The forgery-exponent comparison concerns public observations under its ideal-experiment assumption.
