# Table 1: key expansion and signing of fixed-point C implementations

This directory contains the harness behind Table 1 of the papers and the split of the signing-time difference at Pornin+SamplerZAC. It measures:

* **Ours** (O): `implementation/c` of this repository: the SamplerZAC signer (376 SHAKE256 bytes per 128 draws, Falcon+ retry rule) and its key expansion. Transforms are not cached.
* **Pornin** (P): `c-fn-dsa-fx32.64` at `10e9c031bce4705965305bb7e5923f8cd8e286e5`, unmodified.
* **CRYPTO**: De Almeida Braga et al., `fixed-point-c` at `ad1e5bf7714d53230ad457364db8a46a1b459c94`, fixed-point mode 2, unmodified, with its own sampler and ChaCha20.
* **Pornin+SamplerZAC** (H, signing only): Pornin's signer in which the two `x_sampler_next` calls of the expanded-key leaf become one call of our SamplerZAC on the pair (`pornin_samplerzac.py`). Centers, residuals, divisions, FFT, NTT, expansion and the retry loop stay Pornin's. H is linked with the `direct_leaf_group.o` that our library build produced, with the same flags as O.
* **Decoder control** (AVX2 signing only, not a Table 1 row): our library built with `SCALAR_DECODER=1`, which decodes the sampler descriptors with the scalar decoder (the method of the Rust crate) instead of our AVX2 decoder. Its signatures must equal those of O.

Each implementation keeps its own random generator; H uses Pornin's SHAKE stream.

## Reproduce

On x86-64 Linux with Python 3, Git, GNU Make, tar, `ar` and Clang 18, from a clean checkout:

```sh
bash benchmarks/table1/run.sh WORKDIR        # full run; WORKDIR must lie outside this repository
python3 -B benchmarks/table1/verify.py WORKDIR
python3 -B benchmarks/table1/decompose.py WORKDIR
```

`run.sh` clones the two published implementations into `WORKDIR/up-braga` and `WORKDIR/up-pornin` on first use, from <https://github.com/fixed-point-fndsa/fixed-point-c> and <https://github.com/pornin/c-fn-dsa-fx32.64>, and checks that the pinned revisions of [`inputs.json`](inputs.json) are present. It writes `WORKDIR/{scalar,avx2}-{sign,expand}` and `WORKDIR/decompose.json`. Variables: `CC` (default `clang-18`), `CPU` (logical processor, default 3), and `SIGN_ARGS` / `EXPAND_ARGS` (extra arguments of `measure.py` / `expand.py`; for a quick test, for example, `SIGN_ARGS="--passes 2 --allow-dirty" EXPAND_ARGS="--rounds 8 --seeds 1 --allow-dirty"`).

## Source pinning and manifest

Before building, the scripts record the commit of this repository and refuse uncommitted changes in `implementation/`, `benchmarks/` or `validation/`. They extract that commit with `git archive` and build only from the export; the comparators are extracted from their pinned revisions the same way. Results must go outside the repository. At the end the scripts check that the commit and the cleanliness did not change. They stop, before timing, if a key input, our expanded key or the driver differs from `inputs.json`, if the decoder control expands a key differently, if the leaf object linked into H differs from the one in our library, or if the H diagnostics fail; they stop after timing if the decoder control signed differently. `--allow-dirty` builds from a copy of the working tree for test runs; such results are marked and `verify.py` rejects them unless given `--allow-dirty`.

Each `summary.json` contains a manifest: the commit and the tree hashes of `implementation/rust`, `lean`, `implementation/c` and `benchmarks` at that commit; the SHA-256 of every exported file; the upstream pins; every command run with its argv and working directory, including the compile and link commands that make executed; the compiler, linker, libc, make, ar, tar, git, Python and Valgrind versions with the compiler and linker hashes; and the host (kernel, processor, microcode, hypervisor and WSL flags, frequency governors, CPU affinity). The signing summary also has the H patch with the hashes of the patched files, the leaf object hash, the self-test results, the H diagnostics, the hashes of the libraries and executables, and the transcript digests.

## Build profiles

The two profiles carry the names of the papers; the scripts and result directories call them `scalar` and `avx2`. All builds use `-O3 -DNDEBUG -std=gnu11 -fno-strict-aliasing -fPIC -mtune=generic`.

* **Portable** (`--profile scalar`): `-march=x86-64` without auto-vectorization (`-fno-vectorize -fno-slp-vectorize`) and without explicit SIMD paths (`FNDSA_SSE2=0`, `FNDSA_AVX2=0`, `FNDSA_NEON=0`, `FNDSA_NEON_SHA3=0`, `FNDSA_UNALIGNED_16=0`, `FNDSA_UNALIGNED_64=0` for Pornin, H and ours; `FALCON_AVX2=0 NTRUGEN_AVX2=0` for CRYPTO). Our library is built with `SIMD=0`.
* **AVX2** (`--profile avx2`): `-march=x86-64-v3` with auto-vectorization and every hand-written SSE2/AVX2 path of each code base (ours with `SIMD=auto`). CRYPTO is built with `FALCON_FPR_MODE=2 FALCON_AVX2=0 NTRUGEN_AVX2=0` and auto-vectorization: its fixed-point mode has no hand-written AVX2 path.

## Protocol

* **Signing** (`measure.py`): portable P, H, O and CRYPTO; AVX2 P, H, O, CRYPTO and the decoder control. The driver [`../sign_only.c`](../sign_only.c) opens each key before the clock and times each public signing call up to the padded signature with `CLOCK_THREAD_CPUTIME_ID`. After the clock it verifies every signature with the implementation's own verifier and appends it to a transcript; the raw CSV keeps the SHA-256 of every timed signature. O and the decoder control open our expanded key and sign with `falcon_sign_tmp` into a working buffer of 34n + 31 bytes that the driver allocates once, before the clock, as Pornin's signer uses its `tmp` buffer; P, H and CRYPTO open their secret keys. The run has 20 passes, each with its own shuffled key order; within a pass, the order of the signers rotates by key position and pass, and the CSV records each call's position and the signer that ran before. Per pass, key and signer, one process makes 4 warmup calls and 32 timed signatures. Our builds also run the C self-test.
* **H diagnostics** (signing, not timed, in both profiles): a separate diagnostic tree adds trace hooks, a forced rejection and a test entry to the H units (`pornin_samplerzac.apply_diagnostics`; the timed H build never contains them). `hybrid_diag.c` signs 40 messages per key (`--diagnostic-rounds`), and every signature must pass Pornin's verifier. `hybrid_check.py` then works from the keys and inputs alone, with `hashlib` and the Python leaf model `samplerzac_model.py`:
  * It recomputes Pornin's hedge (domain `20261008`) and, for each attempt with its one-byte counter, the SHAKE256 stream. The recorded nonce and every recorded 376-byte block must equal the 40 bytes and the following blocks of that stream.
  * It checks the schedule: n pairs and n/64 blocks per attempt, pair k at slot k mod 64, a refill at slot 0 and nowhere else, and the signature's nonce equal to that of the last attempt.
  * It replays every pair: floor and fraction of both completed centers, the projection of the stored isigma word on [V−, V+], both draws on the recomputed block, the integers before narrowing and the reserve counter after the draw.
  * It asserts that no width is projected for these keys and that the integers fit int16 before narrowing.
  * A run that rejects attempt 0 of every signature checks the next attempt's nonce, its first block, slot 0, the reserve reset and verification.
  * Synthetic adapter inputs (negative centers, fractions next to one half, widths at and beyond V− and V+, blocks that exhaust the seven reserve words) are compared with the model.
  * The same program built with the unmodified Pornin units must produce byte-identical expanded keys and verified signatures.
  * The conditional jumps of the deepest leaf function of H and of Pornin are recorded.
* **Expansion** (`expand.py`, timers in `clock_api.c`, wrappers `braga_api.c` and `pornin_api.c`): P, O and CRYPTO in both profiles.
  * Our timed call runs `falcon_prepare_q64_tmp` from the secret key and opens the signing context. This covers decoding, computing h and G, the checks including fG − gF = q, and writing the expanded key.
  * CRYPTO and Pornin are timed through their public expansion functions, which also read only the secret key. Their public keys are checked before timing.
  * The run has five shuffled expansion series in one process, each with its own seed, 6 warmup passes and 128 timed passes. The key order is shuffled per pass and the implementation order per key.
* **Medians**: the signing and expansion medians pool 4,480 (n = 512) or 1,920 (n = 1024) calls per implementation.
* **Decomposition** (`decompose.py`): per profile and degree, from the signing run, the pooled medians P, H and O, leaf = P − H, other = H − O and total = P − O in µs and in percentage points of P, the per-pass differences of the pass medians (median, interquartile range, range, signs) and 95% intervals from resampling whole passes. Signs are kept as measured.
* **Keys**: the seven Falcon-512 and three Falcon-1024 fixture keys listed in `inputs.json`. `keys.py` re-encodes them for CRYPTO and checks the public-key binding.

The phase split of signing (H versus O) and expansion (P versus O) is in [`../phases/`](../phases/README.md).

## Results

A run writes its results to `WORKDIR` outside the repository. The Table 1 numbers of the papers come from a run of `run.sh` at commit `8a187794b2ece344ea66fd5917bc7af5cf5ec9ff` on an Intel Core i7-9700K (logical CPU 3, Clang 18.1.3, Linux under WSL2), stored in `results/campaign_20261209/` (`scalar-sign`, `scalar-expand`, `avx2-sign`, `avx2-expand`, `decompose.json`). The C sources, test keys and benchmark scripts in this snapshot match the measurement revision. To repeat the run, execute `bash benchmarks/table1/run.sh WORKDIR` from the repository root. `verify.py` recomputes every count, median and pass or series median from the raw files, fails if a required signer or a (pass, key, signer) cell is missing, and checks that the four runs share the commit, a clean tree, the compiler, the kernel, the processor and the CPU affinity. It prints the Table 1 rows (CRYPTO, Pornin, ours), the reductions 1 − ours/other, and H and the decoder control as controls.

## Files

* `run.sh`, `measure.py`, `expand.py`, `verify.py`, `decompose.py`: run and check.
* `pornin_samplerzac.py`, `hybrid_diag.c`, `hybrid_check.py`, `samplerzac_model.py`: Pornin+SamplerZAC, its diagnostic driver, the independent checks and the Python leaf model.
* `inputs.json`: keys, pinned comparator repositories and revisions, driver and key-input hashes.
* `comparators.py`: unit lists, source pinning, `git archive` export and the manifest.
* `keys.py`: CRYPTO key encoding.
* `clock_api.c`, `braga_api.c`, `pornin_api.c`: expansion timers and wrappers.

`inputs.json`, `comparators.py`, `keys.py`, `clock_api.c` and the two wrappers are shared with [`../phases/`](../phases/README.md) and [`../samplerz_fullbyte/`](../samplerz_fullbyte/README.md).
