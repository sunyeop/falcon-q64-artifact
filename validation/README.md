# Implementation checks

Run from the repository root on x86-64 Linux. These checks require Python 3.9 or later, GNU Make, GCC or Clang, Rust with Cargo, and the crate dependencies in `implementation/rust/Cargo.lock`. The stable Rust 1.100.0 toolchain and GCC 13 were used to test the release. Install the dependencies once, then run the validation offline.

```sh
(cd implementation/rust && cargo fetch --locked)
python3 -B validation/check_implementations.py
python3 -B validation/check_implementations.py --sampler independent80 --cc gcc --sanitizers
python3 -B validation/compare_signatures.py --cc gcc clang-18
python3 -B validation/compare_signatures.py --sampler independent80 --cc gcc clang-18
python3 -B validation/compare_signatures.py --cc gcc clang-18 --rounds 8 --forced-retry 25000000 53500000
python3 -B validation/compare_tables.py --cc gcc
python3 -B validation/pornin_hash.py --pornin PATH_TO_C_FN_DSA_FX32_64_CLONE
python3 -B validation/selfadj_oracle.py --cc gcc clang-18   # needs python-flint (checks/requirements.txt)
```

The scripts build and test a temporary copy of the implementation. They cover the portable C build (`-march=x86-64` without auto-vectorization or SIMD paths), Rust and, where the CPU supports x86-64-v3, the AVX2 C build (`-march=x86-64-v3` with them).

`check_implementations.py` and `compare_signatures.py` select the shared reserve by default. Use `--sampler independent80` to test independent 80-bit inputs. The scripts select the same variant for C and Rust, including the optional sanitized C build. The two variants use different parts of the SHAKE256 stream, so each has its own retry cases and reference transcript.

To compare signing times on the same inputs, run the following for each sampler.

```sh
for sampler in shared independent80; do
    python3 -B validation/compare_signatures.py --sampler "$sampler" --cc clang-18 \
        --rounds 32 --timing-passes 10 --out "${sampler}-results"
done
```

Each pair of builds uses the same target architecture. The portable pair disables automatic vectorization in both compilers. The x86-64-v3 pair allows automatic vectorization and the C library's explicit SIMD paths.

The script discards one full warm-up process per language. Each measured pass then starts a fresh process for each language, alternating which runs first. There is no warm-up inside a measured process. The Linux drivers time individual signing calls, excluding expansion, input generation, verification and file I/O. All transcripts must match the previously verified signatures for that sampler. For each degree the console reports the median of the per-process medians. The JSON file records both medians and means for every pass in microseconds per signature. Each call includes any retries.

`check_implementations.py` runs the C self-tests (known answers, all 2^20 shared or 2^16 independent prefixes at both degrees, low-word comparisons, tree rounding and clipping, center limits, attempt index, heap clearing) and the Rust tests, then compares the two languages on the known-answer inputs:

- For the 16 test key pairs, Rust and each C build expand the keys and sign four messages per key. The test compares all 16 expanded keys and all 64 signatures byte for byte and checks their recorded digests. It calls the pinned FN-DSA verifier, compares heap and caller-supplied expansion buffers at five address offsets, and compares single-call and reusable-key signing.
- An independent Python calculation checks 10 further signatures across both degrees. It derives the salt and hash target, decodes the padded signature, reconstructs the other polynomial from the public key, and checks the coefficient cap and squared norm. Inputs include empty messages, SHAKE block boundaries and a 255-byte context.

Pass `--sanitizers --cc gcc` to add C builds with AddressSanitizer and UndefinedBehaviorSanitizer, `--scalar-only` to build only the portable C library, and `--json result.json` to record the build profiles, per-degree digests and test counts.

`compare_signatures.py` compares the 16 expanded keys and the signatures of 16 keys × 800 distinct inputs (12,800 signatures, by default) between Rust and each C build, both signing with a caller workspace reused for all signatures of a key (`falcon_sign_tmp`, `SigningKey::sign_into`); the C driver checks every signature with the pinned FN-DSA verifier. Each message and entropy starts with the round number as LE32, so no input repeats; the script checks this. From the secret keys alone, the script recovers the attempt index of every signature (the salt is SHAKE256(hedged ‖ LEB128(j))[0:40]) and reports per degree the number of calls accepted after a retry and the total number of rejected attempts; it asserts that four fixed inputs (two at each degree) are accepted only after a retry. It fails if the AVX2 build cannot run, unless `--portable-only` is given, and `--out DIR` keeps the transcripts and a JSON record. `--forced-retry N512 N1024` repeats the comparison on test-only copies of the C and Rust sources whose squared-norm bounds are lowered to N512 and N1024; with the bounds above, most attempts are rejected; the script asserts that retries and attempt indices of 128 and more (two-byte LEB128 labels) occur at both degrees.

`compare_tables.py` writes every constant table from the C library (`implementation/c/test/table_dump.c`) and from Rust (the test in `implementation/rust/src/table_dump.rs`) and compares them word by word: the transform tables of key expansion, the rotation and slope words of the traversal, the transform tables modulo q and q', the leaf interval layouts and the degree constants. It prints the SHA-256 of each table. It also applies the conversions of a signed value to a residue modulo p, for p = q' = 18433 and p = q = 12289, to every 16-bit value: Rust and the portable C build compute f_p(z) = z for z ≥ 1, p + z for −p < z ≤ 0 and (2^16 + p + z) mod 2^16 for z ≤ −p. The SIMD paths of c-fn-dsa, which the AVX2 build runs, differ from f_p only at z = −32768, outside the inputs that occur (modulo q': sampled coordinates in [−32766, 32765] and centered products in [−6144, 6144]; modulo q: centered values in [−9216, 9216]); the script checks this.

`selfadj_oracle.py` checks the real self-adjoint FFT of the Gram polynomial and the root division in key expansion. It computes the corrected constant products, the transforms and the root components with Python integers and compares them word for word with each C build (`implementation/c/test/selfadj_dump.c`) and with Rust: products by every constant at random words of both signs and at words whose rounding falls on a half; the transforms of the 16 test keys' Gram polynomials, of random coefficients in [−16822, 16822] and of extreme patterns; and root components (admission of the Gram word, the dummy denominator q for a rejected one, the normalized Newton reciprocal and the rounded product) for Gram words on both sides of 16, 2^24 and every power of two in between, outside the admission interval and at random, seed products and final products that fall on a half, and cross words of both signs up to the 128-bit extremes. For these admitted cases it also checks the reciprocal and component error bounds with exact rationals. It reports the largest intermediate magnitude. With python-flint balls it then checks the slot order on two keys per degree: each transformed value lies within 2^−40 of a(ζ_j), ζ_j = exp(iπ(4 rev(j) + 1)/n), and each root component of the C expanded key lies within 2^−30 of B(ζ_j)/a(ζ_j) at the same ζ_j; it prints the largest differences.

`pornin_hash.py` checks that the 40-byte hash of f and g stored in our expanded key equals the `hashed_fg` of Pornin's `expand_skey` and SHAKE256(f ‖ g)[0:40] for the 16 test keys.

These known answers describe the implementation and encoding in this artifact. The distribution and expansion proofs are documented in the manuscript and Lean companion.
