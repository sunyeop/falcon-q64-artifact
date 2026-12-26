# Implementation checks

Run from the repository root on x86-64 Linux. These checks require Python 3.9 or later, GNU Make, GCC or Clang, Rust with Cargo, and the crate dependencies in `implementation/rust/Cargo.lock`. The stable Rust 1.100.0 toolchain and GCC 13 were used to test the release. Install the dependencies once, then run the validation offline. Run Python with assertions enabled. The scripts that use assertions stop if `-O` or `PYTHONOPTIMIZE` disables them.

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

The scripts use temporary build directories and set `SCALAR_DECODER=0` explicitly. They cover the portable C build (`-march=x86-64` without auto-vectorization or SIMD paths), Rust and the AVX2 C build (`-march=x86-64-v3` with auto-vectorization and SIMD paths). The AVX2 build requires an x86-64-v3 CPU.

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

`check_implementations.py` runs the C self-tests (known answers, all 2^20 shared or 2^16 independent prefixes at both degrees, low-word comparisons, tree rounding and clipping, center limits, attempt index, heap clearing) and the ordinary Rust tests. It skips exactly two Rust dump tests and excludes them from the pass count. The JSON field `rust_dumps_skipped` lists their names. Run `compare_tables.py` and `selfadj_oracle.py` separately to exercise these tests.

- For the 16 test key pairs, Rust and each C build expand the keys and sign four messages per key. The test compares all 16 expanded keys and all 64 signatures byte for byte and checks their recorded digests. It calls the pinned FN-DSA verifier, compares heap and caller-supplied expansion buffers at five address offsets, and compares single-call and reusable-key signing.
- An independent Python calculation checks 10 further signatures from portable C across both degrees. These fixed inputs all use attempt zero. It derives the salt and hash target, decodes the padded signature, reconstructs the other polynomial from the public key, and checks the coefficient cap and squared norm. Inputs include empty messages, SHAKE block boundaries and a 255-byte context.

Pass `--sanitizers --cc gcc` to run the C tests and the C table dump under AddressSanitizer and UndefinedBehaviorSanitizer, `--scalar-only` to build only the portable C library, and `--json result.json` to record the build profiles, per-degree digests and test counts.

`compare_signatures.py` compares 16 expanded keys and, by default, 800 signatures per key (12,800 signatures) between Rust and each C build. Both drivers reuse one workspace per key (`falcon_sign_tmp`, `SigningKey::sign_into`). The C driver verifies every signature with the pinned FN-DSA verifier. The message and entropy start with the round number in LE32 except for one fixed input at Falcon-512, key 5, round 26. The script checks that the inputs for each key are distinct.

The default 800 rounds give the following SHA-256 digests of the expanded keys and signatures. For each sampler the Rust output matched portable and AVX2 C builds with GCC and Clang.

| Sampler | Transcript SHA-256 |
|---|---|
| `shared` | `0ec887f0a2b9d846989eacbd617659b78a5af92d4fb169ff003dcce352a562e0` |
| `independent80` | `003cb1d9220569f20b16145d95986e102efdba17858e8327c14ab53a264f8819` |

The script reconstructs each attempt index from the secret key, signing inputs and signature salt `SHAKE256(hedged ‖ LEB128(j))[0:40]`. It searches indices below `--attempt-limit` (default 4096) and reports the number of calls accepted after a retry and the total number of rejected attempts per degree. The default run checks four known retries, two at each degree. Shorter runs check only the known cases within the requested rounds. Use `--portable-only` to omit the required AVX2 build and `--out DIR` to keep transcripts and a JSON record.

`--forced-retry N512 N1024` runs the comparison on test-only source copies with lower squared-norm bounds. With the bounds in the example above, most attempts are rejected. At each degree, the script requires an accepted attempt with a two-byte LEB128 label (128 ≤ j < 16384). It counts longer labels separately.

`compare_tables.py` writes every constant table from the C library (`implementation/c/test/table_dump.c`) and from Rust (the test in `implementation/rust/src/table_dump.rs`) and compares them word by word: the transform tables of key expansion, the rotation and slope words of the traversal, the transform tables modulo q and q', the leaf interval layouts and the degree constants. It prints the SHA-256 of each table.

The conversion check compares all 16-bit inputs against the word map used by Rust and portable C for p = 18433 and p = 12289. This map leaves positive z unchanged and returns (p + z) mod 2^16 otherwise. It gives the canonical representative in [1, p] for −p < z ≤ p. The script requires exact agreement on all inputs for Rust and portable C. For AVX2, only z = −32768 may differ, outside all signing ranges. The check also requires agreement throughout those ranges, including sampled coordinates in [−32766, 32765] and centered products in [−6144, 6144] for p = 18433, and centered values in [−9216, 9216] for p = 12289.

`selfadj_oracle.py` checks the real self-adjoint FFT of the Gram polynomial and the root division in key expansion. It computes the corrected constant products, the transforms and the root components with Python integers and compares them word for word with each C build (`implementation/c/test/selfadj_dump.c`) and with Rust: products by every constant at random words of both signs and at words whose rounding falls on a half; the transforms of the 16 test keys' Gram polynomials, of random coefficients in [−16822, 16822] and of extreme patterns; and root components (admission of the Gram word, the dummy denominator q for a rejected one, the normalized Newton reciprocal and the rounded product) for Gram words on both sides of 16, 2^24 and every power of two in between, outside the admission interval and at random, seed products and final products that fall on a half, and cross words of both signs up to the 128-bit extremes. For these admitted cases it also checks the reciprocal and component error bounds with exact rationals. It reports the largest intermediate magnitude. With python-flint balls it then checks the slot order on two keys per degree: each transformed value lies within 2^−40 of a(ζ_j), ζ_j = exp(iπ(4 rev(j) + 1)/n), and each root component of the C expanded key lies within 2^−30 of B(ζ_j)/a(ζ_j) at the same ζ_j; it reports upper bounds on the largest differences as powers of two.

`pornin_hash.py` checks that the 40-byte hash of f and g stored in our expanded key equals the `hashed_fg` of Pornin's `expand_skey` and SHAKE256(f ‖ g)[0:40] for the 16 test keys.

For the scope of the proofs and instructions for extracting each current Rust variant, see [Current Rust translation](../README.md#current-rust-translation).
