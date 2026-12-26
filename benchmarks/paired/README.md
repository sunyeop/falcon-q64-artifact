# Expanded-key signing in C and Rust

Run from the repository root on Linux x86-64 with Clang 18, a Rust 1.100
toolchain and a local clone of [Pornin's fixed-point signer](https://github.com/pornin/c-fn-dsa-fx32.64)
containing the revision pinned in [inputs.json](../table1/inputs.json). The output directory must be new and
outside this repository.

    python3 -B benchmarks/paired/compare.py --pornin /path/to/c-fn-dsa-fx32.64 \
        --cpu 3 --passes 20 --out ../paired-signing

Each profile compares Pornin's expanded-key C signer with both SamplerZAC
variants in C and Rust. The scalar profile disables loop and SLP vectorization.
The x86-64-v3 profile permits auto-vectorization and the C implementations'
explicit SIMD paths. Rust uses no explicit SIMD. The timed operation is a
complete public signing call with all retries. Key preparation and signature
verification fall outside the timer. Each implementation reuses its workspace.
Rust has a typed signing workspace separate from the verifier's buffer.

The script checks the original driver hash, then initializes its output buffer
with calloc in the temporary copy for all five executables. Rust borrows this
initialized buffer as a byte slice through a benchmark-only adapter. The
adapter invokes the unmodified safe Rust crate. All executables verify each
signature before starting the next call.

Each pass shuffles seven Falcon-512 and three Falcon-1024 keys and rotates the
signer order. A signer receives the same four-byte messages, empty context
and 40-byte external seeds as its peers. The internal streams depend on the
implementation. Each run discards four warmups per key and records thread CPU
time for 32 calls. The summary reports medians in nanoseconds over all timed
calls at each degree and separately by pass. The script checks all C/Rust
transcripts for each variant, including warmups, and compares the timed
signature hashes across CPU profiles.

The results compare complete signers on this fixture set. For a controlled
change of the leaf sampler alone, see the hybrid experiment in ../table1.
