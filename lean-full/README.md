# Falcon and SamplerZAC in Lean

This project proves the results of the full paper for both SamplerZAC variants in [Rust revision 359357a](https://github.com/sunyeop/falcon-q64-artifact/tree/359357a69fad44a0a7e29051f36094d3050b4636/implementation/rust). The two builds share the statements of Theorem 5. Both builds can be checked without the manuscript. The C implementation is outside the verification.

| Build profile | Rust sampler | Fresh sampler bytes per block |
| --- | --- | --- |
| `shared` | Default, 20-bit prefix at each draw and seven shared 64-bit words | 376 for 128 draws |
| `independent80` | One independent 80-bit input at each draw | 640 for 64 draws |

Start with [FullStatement.lean](FalconQ64/Refine/FullStatement.lean) for the conclusions, or follow [one draw](FalconQ64/Math/SamplerExamples.lean) to see why two equal outputs can leave different numbers of reserve words. The [proof guide](PAPER_AND_LEAN.md) separates the mathematics, the correspondence with the Rust functions and the results about the extracted signer. The [verification record](notes/Verification.md) gives the results for both builds.

## Main statements

Import `FalconQ64` in the chosen profile. The following declarations are in `FalconQ64.Refine.FullRust.Forgery`.

| Secret source and adversary randomness | Falcon-512 | Falcon-1024 |
| --- | --- | --- |
| Independent, discrete | `Inputs.theorem5_reached_512` | `Inputs.theorem5_reached_1024` |
| General joint probability law | `Oracle.theorem5_reached_512` | `Oracle.theorem5_reached_1024` |
| Loss in bits | 0.198 for $0\leq\lambda\leq128$ | 0.560 for $0\leq\lambda\leq256$ |

Suppose the average forgery probability against the ideal integer signer is at most $2^{-\lambda}$. With fresh independent uniform bytes for each attempt, the forgery probability is then at most $2^{-(\lambda-\Delta_n)}$. The last row gives the loss $\Delta_n$. The bound for the deployed SHAKE stream adds a separate event-specific distinguishing advantage. Lean gives no numerical estimate for this extra term.

The adversary can make up to $2^{64}$ **adaptive signing queries**. Each completed call reveals a signature or failure and that call's retry count. A completed failure counts as a query and its input is recorded for the freshness test. The proof compares stopped executions using a private record of $N=18\,492\,860\,933\,893\,825\,496$ attempts.

The public entry point is the extracted `falcon_scalar.signing.sign_prepared` applied to bytes returned by the extracted `preparation.prepare_key_q64`. Rust returns an optional signature. The retry count comes from the operational trace of the extracted loop. Checked arithmetic errors are distinguished from completed failures. The theorem also charges execution errors to the event bound. The four entry points require the one-query salted hash test for each request reachable under either the ideal or the fresh-byte signer. Hashing must terminate for every possible 40-byte salt on such a request. The corollaries `Inputs.theorem5_512`, `Inputs.theorem5_1024`, `Oracle.theorem5_512` and `Oracle.theorem5_1024` accept the simpler premise for every request on a registered key.

Theorem 5 holds for any common verifier. `Inputs.theorem5_public` and `Oracle.theorem5_public` specialize it to `Math.FullPublicSignature.verify`, a mathematical check of the public-key bytes, message and context, salt, signed coefficients, padded encoding and signing gates. Under the external contracts and hash termination for the request, `Refine.FullRust.KeyInput.verify_prepared` proves that every signature returned by `sign_prepared` on a registered key from `prepare_key_q64` passes this check. This property holds for any signing bytes.

## Checking the arguments

[PaperProofAudit.lean](FalconQ64/Refine/PaperProofAudit.lean) follows the Lean proof terms for the numerical and probabilistic steps. It checks the Gram and cross passes on a common transform buffer, the division and width bounds, the level induction and the signed block comparison. [FullStatementAudit.lean](FalconQ64/Refine/FullStatementAudit.lean) checks the paths from each public result and the separate definition of the ideal experiment. For both public forgery theorems, it follows the proof bodies through the selected sampler, reconstruction and the retry bound. It rejects use of the other feature's candidate comparison or random word reader. These audits run when importing the project root.

The full-support comparison uses summable distributions on integer paths. In Appendix C.5 the remaining reserve is hidden from the observer. The proof mixes over those states by convexity before applying the recurrence. The four Appendix C.4 trees certify the upper bounds to six decimal places in units of $2^{-81}$ nats. The uniform-target rejection calculation is checked both by powering the mass polynomial and by its coefficient recurrence. Lean also checks the twelve-decimal ceilings of the analytical bounds printed by `check80.py`. The interval implementations use integer and rational arithmetic in Lean and 288-bit Arb in the paper.

## Tools

Start in the root of a Git clone of this repository and use Bash. The tested configuration uses x86-64 Linux, Python 3.12, Git, a C toolchain, rustup and elan. The commands also need `curl`, `tar`, `gzip`, GNU coreutils and diffutils.

The extraction step reads the Rust code, extraction script and external models from commit `359357a`. Use a clone with that commit in its history. For a source archive without Git history, skip the extraction command and verify the included Lean sources directly.

```bash
set -eu
export ARTIFACT="$(pwd -P)"
cd lean-full
project=$(pwd -P)
sha256sum -c SOURCES.sha256
python3 -B scripts/source_manifest.py
python3 -B scripts/source_graph.py
python3 -B scripts/test_verification.py
mkdir -p .build
tools_dir=$(mktemp -d "$project/.build/tools-XXXXXXXX")
tag=nightly-2026.11.20-d86aa34
curl -fL "https://github.com/AeneasVerif/aeneas/releases/download/$tag/aeneas-linux-x86_64.tar.gz" -o "$tools_dir/bundle.tar.gz"
(cd "$tools_dir" && echo '2108f51b806092c1d710bda22b60a5868309c799e7bdada83b9645693ff6c48d  bundle.tar.gz' | sha256sum -c -)
mkdir "$tools_dir/aeneas"
tar xzf "$tools_dir/bundle.tar.gz" -C "$tools_dir/aeneas"
export RUSTUP_TOOLCHAIN=nightly-2026-09-17
rustup toolchain install "$RUSTUP_TOOLCHAIN" --profile minimal --component rustc-dev --component rust-src --component llvm-tools
export LD_LIBRARY_PATH="$(rustc --print sysroot)/lib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
export PATH="$tools_dir/aeneas:$PATH"
elan toolchain install leanprover/lean4:v4.36.0-rc2
cd "$tools_dir/aeneas/backends/lean"
lake exe cache get
lake build Aeneas
```

The release contains Charon `9e193f0317dacc822cc864c1798b117c70dcf7df` and Aeneas `d86aa34c75fd036ac139eb6e65da1cacc5492d0f`. The backend manifest pins Mathlib to `9d581dfff2e41de989072ea63abf3daf69311520`. The proof driver compiles any missing imports required for hash termination from those Mathlib sources in a project-local supplement.

## Verify both extractions and builds

From the backend directory in the same shell, run

```bash
(cd "$project" && bash scripts/extract_full.sh --check)
export LEAN_NUM_THREADS=2
lake env python3 -B "$project/scripts/verify_full.py" --lean-only --fresh --cache publication -j 3 --replay
```

Use a new cache name for a fresh run. To resume an interrupted build, use the same name and omit `--fresh`. Reduce `-j` to limit concurrent module builds. A full run can take several hours.

The first command compares both freshly extracted trees with the checked-in definitions. The `--lean-only` flag runs the proof checks without reading the manuscript repository or repeating extraction. The JSON report records this second step, so `checked_extraction` is false when running the commands separately.

The driver compiles each profile separately. It checks the imported module inventory, proof dependencies and `#print axioms` results. [compare_profiles.py](scripts/compare_profiles.py) checks ten public theorem types in two printing modes, thirteen common definitions, the two distinct leaf profiles and the axiom sets for common named declarations. With `--replay` it also runs `leanchecker --fresh --verbose FalconQ64` once per profile. A successful run writes logs and `verification.json` under `.build/publication/reports/verification-*`. An interrupted run has logs but no final report.

To check selected declarations in a development cache, stay in the backend directory and run

```bash
m=FalconQ64.Refine.FullRust.Forgery
for p in shared independent80; do
  lake env python3 -B "$project/scripts/full_build.py" "$p" FalconQ64.Refine.FullStatementAudit \
    -j 2 --audit --axioms "$m.Inputs.theorem5_reached_512" "$m.Inputs.theorem5_reached_1024" \
    "$m.Oracle.theorem5_reached_512" "$m.Oracle.theorem5_reached_1024"
done
```

The default source tree selects shared. `profiles/independent80/` replaces the generated modules and a small set of profile-specific bridges. The module names coincide, so keep the object paths separate. The development driver reuses only identical source dependency closures outside the generated namespace. Fresh builds disable this optimization. From `lean-full/` in the same Lean environment, `python3 scripts/build.py --profile shared FalconQ64` and `python3 scripts/build.py --profile independent80 FalconQ64` forward to this driver. Specify at least one target module.

## Additional checks

```bash
cd "$project"
python3 -B scripts/direct/full_moment.py --check
```

To run the focused leaf build and axiom checks with the same backend, use the following command.

```bash
(cd "$tools_dir/aeneas/backends/lean" && lake env python3 -B "$project/scripts/direct/full_moment.py" --lean)
```

`extract_full.sh` obtains the artifact via a pinned Git archive. It checks the split functions, external templates, external definitions and the packed rotation table against the Rust source. `--install` is reserved for regenerating the two checked-in trees. No generated Lean file requires hand editing.

The proof checks use the Python standard library. The separate generators `scripts/direct/gen_decoder.py` and `scripts/direct/polycert.py` use `python-flint` and `mpmath`, respectively.

The [recorded run](notes/Verification.md) also checked the hashes of the manuscript and its numerical script at revision `b4413e1`. With a local checkout of that revision, set `PAPER_REPO` to its absolute path and run `python3 -B scripts/check_paper.py --pins-only` from `lean-full/`. The optional numerical comparison uses `python-flint==0.9.0` and `python3 -B scripts/check_paper.py`. Neither manuscript file is needed by Lean.

## Trust and scope

* The mathematical layer uses Lean's standard axioms. The implementation layer also uses the external SHAKE types and operations listed in `scripts/full_build.py`. No random oracle or forgery probability bound is declared as an axiom.
* The statement separates the external SHAKE contracts, the independent-byte experiment, termination of reached salted hashes, the one-query salted hash test at $2^{-16}$, and the assumed ideal signer security. `ClearOk` specifies successful return from the modeled clear operation. Physical memory erasure is outside the contract. The general probability-space version requires measurable key selection, seed selection at each index and adversary actions. The verifier is a common predicate.
* The theorem concerns valid encoded private keys. Matching the stored public-key hash is required for registered signing. Key generation, third-party verifiers, translation correctness of Charon and Aeneas, Rust compilation, hardware, resource exhaustion and side channels remain outside this proof.
* The [preliminary proof archive](../lean/README.md) covers an earlier shared sampler and has its own numerical bounds.
