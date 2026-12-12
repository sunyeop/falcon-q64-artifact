# Fixed-Point Falcon

This repository accompanies the [preliminary version (PDF)](paper/falcon_preliminary.pdf) of *SamplerZAC: Fast Rejection-Free Leaf Sampling for Fixed-Point Falcon with Concrete Security*. It contains the C and Rust signers, numerical checks and benchmark data. Both signers sample 128 integers from each 376-byte block of SHAKE256 output, evaluate one Gaussian weight per integer and use an 84-bit grid for the probability intervals.

The [signing times](results/campaign_20261209/SUMMARY.md) are measurements of C. Agreement between the two implementations is checked by [byte-for-byte comparisons](validation/README.md) on the test inputs.

| Question | Reproduce from the repository root |
|---|---|
| Do the generator bounds, sampler constants and reported probability bounds hold? | Install `python -m pip install -r checks/requirements.txt` in a virtual environment and run `python checks/run.py`. For the generator alone use `python checks/run.py --only generator`. |
| Do the implementations produce the recorded outputs? | On Linux run `make -C implementation/c test` and `cargo test --release --locked --manifest-path implementation/rust/Cargo.toml`. For the AVX2 build (`-march=x86-64-v3`) also run `make -C implementation/c test SIMD=auto`. |
| Which C and Rust outputs agree? | Run `python3 -B validation/check_implementations.py --sanitizers` on Linux. The [implementation checks](validation/README.md) compare expanded keys and signatures byte for byte across Rust and the portable and AVX2 C builds, then check the signatures with the public verifier. |
| Which statements does the Lean kernel check? | The [proof index](lean/PAPER_AND_LEAN.md) links the theorems to their proofs. The [Lean guide](lean/README.md) gives build instructions. The [signing-query bound](lean/FalconQ64/Refine/RustQueries.lean) covers the translated Rust attempts. |
| How was Table 1 measured, and can it be repeated? | From a clean checkout on x86-64 Linux, run `bash benchmarks/table1/run.sh WORKDIR` with `WORKDIR` outside the repository, then `python3 -B benchmarks/table1/verify.py WORKDIR`. The script fetches the two pinned comparator implementations. The [Table 1 README](benchmarks/table1/README.md) gives the protocol and the measured commit, and [the phase measurement](benchmarks/phases/README.md) splits signing and expansion into phases. |
| What does a full-width acceptance test cost in the published SamplerZ? | See [the SamplerZ measurement](benchmarks/samplerz_fullbyte/README.md). |
| Which operations of the C library depend on secret data? | Run `bash benchmarks/ct/ct.sh OUTDIR` on Linux with Valgrind, GCC and Clang 18; the [Memcheck traces](benchmarks/ct/README.md) classify every reported operation of signing, key expansion and key opening. |

The test keys in `implementation/keys` are public fixtures. The signature tests use the raw-message encoding and verifier of Pornin's fixed-point FN-DSA revision `10e9c031`.

## Contents

* `implementation/`: the C library and the Rust crate. Key expansion computes h, G and the determinant check from transforms modulo q², recovers the integer Gram and cross polynomials, evaluates the Gram polynomial with Pornin's real self-adjoint FFT (each public constant product corrected by a 32-bit tail) and the cross polynomial with a complex Q64 FFT, and obtains the root components with Pornin's normalized Newton reciprocal, shared by the two components of a slot. Expansion and signing take caller-provided working memory (C `falcon_prepare_q64_tmp` and `falcon_sign_tmp`, Rust `ExpandWorkspace` and `SignWorkspace`) and write directly into the caller's output. The C and Rust code follow the same formulas in the same order; [implementation/README.md](implementation/README.md) describes both.
* `lean/`: the Charon/Aeneas translation of the Rust crate and the Lean proofs. SHAKE256 is not translated: its types and functions are eight external declarations, which enter the main theorem only through stated hypotheses. [lean/README.md](lean/README.md) gives the statements, the build and the axiom check.
* `checks/`: the numerical certificates (Python with python-flint) for the generator, the sampler constants, the key-expansion error bounds and the loss bound.
* `validation/`: byte-for-byte comparisons of C and Rust, the constant tables and the word-level oracle of the key-expansion arithmetic.
* `benchmarks/`: the Table 1 protocol, the phase table, the full-width SamplerZ test and the Memcheck traces.
* `results/campaign_20261209/`: the measurement campaign behind the papers' numbers ([SUMMARY.md](results/campaign_20261209/SUMMARY.md)): Table 1, the split of the signing time, the phase tables, the Pornin+SamplerZAC diagnostics, the full-width SamplerZ test, the Memcheck traces and the C-versus-Rust comparison, with the raw timing files.

## Security bound

Theorem 2 of the [preliminary paper](paper/falcon_preliminary.pdf) covers up to $2^{64}$ adaptive **signing queries**. A call can take several attempts. Both signers report the number of retries with each signature or failure. The theorem assumes independent uniform attempt streams and a PRF advantage of at most $2^{-16}$ for the specified test of the salted hash, along with the key, arithmetic and hash-termination conditions in the paper.

For ideal forgery bounds of $2^{-128}$ for Falcon-512 and $2^{-256}$ for Falcon-1024, the additional loss is at most 0.171 and 0.448 bits, respectively. The [Lean proofs](lean/README.md#signing-queries) include the retry estimate and the resulting query bound. The [Python checks](checks/samplerzac.md) reproduce the sampler estimates and a separate calculation for a fixed number of attempts.

The manuscript and the C and Rust implementations use the key domain \(S\le16822,\ T\le16823\). Each degree has public lower and upper bounds on the stored reciprocal standard deviation (the isigma word of a leaf) and a public sampler scale (`implementation/c/src/params.h`, `implementation/rust/src/scalar.rs`). Both public implementations used for the timing comparison are pinned in the paper and in `benchmarks/table1/inputs.json`.

Table 1 and the other measurements of the papers were taken with the protocols of `benchmarks/` at the measurement revision `8a187794b2ece344ea66fd5917bc7af5cf5ec9ff` on an Intel Core i7-9700K (logical CPU 3, Clang 18.1.3, Linux under WSL2); the results are in `results/campaign_20261209/`, and `python3 benchmarks/table1/verify.py results/campaign_20261209` recomputes the Table 1 medians from the raw files. The Rust crate gives the same expanded keys and signatures as the C library (`validation/compare_signatures.py`: 12,800 signatures, transcript SHA-256 `0ec887f0a2b9d846989eacbd617659b78a5af92d4fb169ff003dcce352a562e0`).

The generator-to-key-condition implication is proved in the appendix "Range and rounding bounds for key expansion" (subsection "Norm bounds for implementations of Falcon key generation") under its arithmetic assumptions. The Rust refinement theorem starts with correctly encoded, matching keys satisfying the key condition and proves successful expansion. Neither implementation recomputes the stored hash of the public key; the theorem's key condition includes it. The sampling laws assume independent uniform sampler bytes. The forgery-exponent comparison concerns public observations under its ideal-experiment assumption.
