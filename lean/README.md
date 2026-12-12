# Rust translation and Lean proofs

The [proof index](PAPER_AND_LEAN.md) links Theorems 1 and 2 of the preliminary paper and their supporting results to the Lean declarations.

The [SamplerZAC artifact](https://github.com/sunyeop/falcon-q64-artifact) includes the [preliminary paper](https://github.com/sunyeop/falcon-q64-artifact/blob/main/paper/falcon_preliminary.pdf) and these proofs in `lean/`. To verify the Lean sources, run `sha256sum -c SOURCES.sha256` in the proof directory.

The translation covers the [Rust crate](https://github.com/sunyeop/falcon-q64-artifact/tree/b43f951d2d7a1a4558ce78404995250922d6dec3/implementation/rust) (Charon/Aeneas output in `FalconQ64/Generated`, never edited; `Funs.aeneas` is the extracted `Funs.lean`, split into the modules `Generated/Funs/P*.lean` by `scripts/split_funs.py`). The mathematical definitions and proofs are in `FalconQ64/Spec`, `Math` and `Cert`; the theorems relating the translated code to these statements are in `FalconQ64/Refine`. The expansion proof is specialized to `S ≤ 16822` and `T ≤ 16823`.

## The signer that is verified

* **Key expansion** (`preparation/mod.rs`: `prepare_key_q64_into` with a caller-provided `ExpandWorkspace`, and `prepare_key_q64`, which allocates the workspace and the output and calls it). Decoding of `(f, g, F)`, `h = g/f mod q`, `G`, the determinant and range checks, the Gram polynomials modulo `q²` (`gram_ntt.rs`), the root spectrum (`strict_spectrum.rs`: the complex Q64 FFT of the cross polynomial, the real self-adjoint FFT of `A = f f* + g g*` with the corrected public-constant products, the Newton root division), the depth-first tree (`strict_tree.rs`) and the compact encoding. The stored public-key hash is copied from the secret key without a check.
* **Falcon+ retry rule** (`signing/mod.rs`: `sign_in_domain`, `attempt_label`, `pseudorandom_stream`, `sample_attempt`). A call computes `mu = SHAKE256(hashed_public ‖ [0, |ctx|] ‖ ctx ‖ msg)` and `hedged = SHAKE256(domain ‖ hashed_fg ‖ mu ‖ seed)` (the 8-byte `domain` is `"FNDSAZAC"` in `sign` and `sign_into`) with `hashed_fg = SHAKE256(f ‖ g)[0:40]` from the expanded key. Attempt `j = 0, 1, …` reads its own pseudorandom stream `SHAKE256(hedged ‖ LEB128(j))`: the first 40 bytes are the salt, the target is `hash_to_point(SHAKE256(salt ‖ mu))`, both centers are recomputed from it, and the sampler reads the following bytes. A rejected candidate starts attempt `j + 1`; an accepted one returns `salt ‖ encode(s1)`; an integer-part failure returns `None`. The attempt index is a `u64` with a checked increment. Lean model: `Spec/DirectModel.lean` (`saltLen = 40`, `attemptLabel`, `attemptStream`, `attemptTarget`, `codeReq`, `StreamModel`, `directAttemptTranscript`, `saltAtt`).
* **Leaf sampler SamplerZAC** (`direct_group.rs`; spec `Spec/DirectGroup.lean`). A block of 376 bytes serves 128 draws: 64 five-byte groups give 128 prefixes of 20 bits, followed by seven 64-bit reserve words. `decode_block` pre-decodes the prefixes into interval descriptors (`descriptor`: the cell of a prefix is its high 14 bits; one interval partition per degree, `STARTS_512` / `STARTS_1024`, 36 intervals, `starts[j] = j` for `j ≤ 22`). A draw compares the uniform 84-bit integer `U = 2^64·row + reserve word` with the endpoint `2^64 hi + lo` of its interval: `endpoint` evaluates `scale·2^{-v²x²/(2 ln 2)}` with a degree-5 Q64 polynomial for `2^{-t/32}` and five squarings. A boundary prefix spends a reserve word; once the reserve is exhausted the sentinel `2^64 − 1` with a strict `<` returns `m`, the nearest integer to the center.

## Signing queries

A signing query can take several candidate attempts. Each completed call returns a signature or failure and its retry count. The adversary chooses the next request from those replies. The ideal and fixed-point experiments have the same interface.

The query theorem assumes independent uniform attempt streams, termination of the target decoder for each possible request and salt, and a [PRF advantage bound](FalconQ64/Math/QueryHash.lean) for each key and message representative. The test receives the first $4n$ bytes of SHAKE256 on the concatenation of a fresh 40-byte salt and the message representative. It returns one if the decoder runs out of input or the fixed-point attempt produces no signature. Its probability of returning one must differ by at most $2^{-16}$ between the salted hash and uniform bytes. The signer still uses the full hash stream.

| For at most $2^{64}$ signing queries | Falcon-512 | Falcon-1024 |
|---|---:|---:|
| Ideal retry probability averaged over uniform targets | < 0.000454 | < 0.002173 |
| Ideal forgery exponent $\lambda$ in bits | $0 \le \lambda \le 128$ | $0 \le \lambda \le 256$ |
| Certified specification loss in bits | < 0.170810 | < 0.447852 |
| Loss bound for translated Rust attempts in bits | 0.171 | 0.448 |

[SigningQueries](FalconQ64/Math/SigningQueries.lean) bounds retries conditionally on each history and compares the experiments over $\lceil401\cdot2^{64}/400\rceil$ attempts. The ideal premise bounds the probability of a forgery within these limits by $2^{-\lambda}$. A caller that stops early can ignore subsequent replies. On the implementation side the proof counts a run as a forgery if the calls exceed the attempt budget or their total number of retries reaches $2^{64}-1$. The latter event covers exhaustion of any single call’s counter.

The [Rust theorem](FalconQ64/Refine/RustQueries.lean) assumes that the reader delivers the sampled streams and that the buffers and message representatives satisfy their specifications. It also accounts for irregular traversals, whose probability over this window is at most $2^{-1718}$. Its conclusion is the bound $2^{-(\lambda-\Delta)}$ with the loss $\Delta$ in the last row.

## Key expansion and fixed-attempt results

`FalconQ64.Refine.Theorem5Direct.theorem5_direct_rust_holds : FalconQ64.Spec.DirectSigner.theorem5_direct_rust` (`FalconQ64/Refine/Theorem5Direct.lean`; the statement is in `FalconQ64/Spec/DirectSigner.lean`). For a SHAKE model `X` with `XofStreams X`, `ClearOk` and `ShakeRefines (prepXof X)`, and every key-domain input (`KeyDomain.Encoded`, `Matching`, `KeyCond`, stored public-key hash equal to the modelled SHAKE of the encoded public key):

* the translated `preparation.prepare_key_q64` returns `some v` with `v` the encoding of an expanded record `t`, and `signing.SigningKey.from_prepared` reads `v` as `key`;
* for every 8-byte domain, every adversary (contexts shorter than 256 bytes), every bound `K` on the number of HashToPoint output words, every `r` and every number of attempts `N < 2^64`:
  1. every output of the translated `signing.SigningKey.sign_in_domain key ctx msg seed domain 0 out work` (output buffer of at least `sigLength` bytes, workspace of the key's degree) is the corresponding call result of the per-attempt transcript `directAttemptTranscript … none N` on the pseudorandom streams that the SHAKE model delivers (`StreamModel`), provided no attempt samples a coordinate with `|z_i| ≥ 18433` (`AttemptsRegular`); the signature area of `out` holds the signature, or zeros on a failure, and the rest of `out` is not written (`callOut`);
  2. on independent uniform pseudorandom streams of `40 + directStreamLen n + r` bytes (`Math.Theorem5.callStreams N …`; `directStreamLen = 3008 / 6016`) this transcript has the transcript distribution of the salted direct attempts `saltAtt (attQd …)` (a uniform 40-byte salt, then the candidate distribution at that salt's target);
  3. `D_β(Q_direct ‖ V1) ≤ directB n N` and `D_γ(V1 ‖ P) ≤ directT n N` bits, both sides with the per-attempt salt rule, `β = 1880 / 3072`, `γ = 5120 / 1664` (Falcon-512 / Falcon-1024), per-coordinate block bound `δ = 2^-78.769 / 2^-79.873`;
  4. the forgery-exponent loss at `λ = Math.ForgeryBound.lamTable n`, `directLoss n N = (1-ab)λ + abT + bB + ab N 2^λ ε / ln 2` is below `0.171 / 0.448` bits (proved: `< 0.1706152 / 0.4473259` for `N ≤ 2^64`).

The exceptional coordinates of clause 1 are covered by the integer-reconstruction exception: a history outside `Math.GateEvents.bad` satisfies the regularity condition (`Spec.DirectSigner.noReconException_of_not_bad`), and `Math.IntegerReference.distP_bad_le` bounds the probability of `bad` under the ideal path distribution by `ε = 2^-871 / 2^-870` per attempt; the same `ε` enters the loss of clause 4.

Corollary in the same file: `direct_forgery_bound` (`Math.DirectTransfer.direct_forgery_transfer_numbers` with the block bound and the loss numbers discharged): for any key distribution of returned keys (`Math.ForgeryBound.ReturnedKey`; `prepare_returnedKey` packages the record of `prepare_key_q64` this way), any request rule `req : Ω → List CandidateOutcome → Option AttemptCtx` (the context of an attempt is its target as a function of the salt) and `N < 2^64` attempts, if the integer-reconstruction experiment with the same fresh-salt rule (`saltAtt (Math.IntegerReference.attInt …)`) has forgery probability at most `2^-λ` for any real `λ ≤ Math.ForgeryBound.lamTable n` (`128` / `256` for Falcon-512 / Falcon-1024), the direct signer's experiment (`saltAtt (attQd …)`) has forgery probability at most `2^-(λ - 0.171)` / `2^-(λ - 0.448)`. The comparison allows events on the entire attempt transcript. The specialization `direct_forgery_bound_table` sets `λ = lamTable n`.

### Irregular attempts in the fixed-attempt experiment

`Math.DirectRegular.irregularStreams_le` bounds the probability of any sampled coordinate with
`|z_i| ≥ 18433` in the first `N ≤ 2^64` direct attempts by `2^-1719` for both degrees, on independent
uniform pseudorandom streams. It bounds the coordinate event before applying the output map:
`Math.IntegerReference.distP_irregular_le` gives `2^-1788` for one ideal path, and
`Math.DirectRegular.distQd_irregular_le` gives `2^-1783` for one direct path. The attempt bound
follows by conditioning on the prior observations and each fresh salt.

`theorem5_direct_rust_except_irregular_holds` proves that outside this event the translated
signing calls agree with the spec transcript for requests chosen from preceding signatures and
failures (without retry counts), wherever `StreamModel` holds and the bounded transcript with
`miss = none` is defined. This form removes `AttemptsRegular` from the call-output agreement
hypotheses and accounts for it by the exceptional event. `direct_forgery_bound_with_exception`
shows that adding `2^-1719` to the direct forgery bound fits within the existing loss limits for
every `λ ≤ lamTable n`.

`Refine.RustForgery.rust_forgery_bound` applies this result to the translated Rust attempt
transcript in the independent sampler-stream model. Each draw of `callStreams` is supplied to the
extracted attempt through a reader delivering those bytes; `XofStreams` still governs the
HashToPoint reader. `Refine.DirectOutput.sample_attempt_eq_with_stream` identifies the original
Rust attempt as the specialization using its original `pseudorandom_stream` source. The observer
uses the returned gate result and signature encoding and retains retries, including at the end of
the `N`-attempt window. The coupling is proved in Lean, using the same streams on both sides.

The next request may depend on each completed call's signature or failure and its cumulative
attempt count. Retries in an unfinished call leave its request unchanged. The theorem assumes
a reader that delivers each sampled stream, well-formed attempt buffers and message
representatives, and termination of each reached HashToPoint call. There is no common word
limit `K`. For an ideal target hash, `ae_hashTerminates_iidByteOracle_atDegree` proves almost
sure termination simultaneously for all queries, as required by `rust_forgery_bound_of_hash_terminates`.
The signing-query proof separately bounds the retry probability. `Refine.RustForgery.preparedKey_spec` connects the key in the experiment to the Rust
preparation and parsing entry points.

Components (all without hypotheses beyond their statements):

| part | theorem | file |
|---|---|---|
| key expansion (Theorem `thm:admission` for the code) | `Refine.Prepare.prepare_key_q64_theorem1`; caller-buffer form `Refine.Prepare.prepare_key_q64_into_theorem1` (workspace from `ExpandWorkspace::new`: `workspace_new_spec`) | `Refine/Prepare.lean`, `Refine/Storage.lean`, `Refine/Gram.lean`, `Refine/Spectrum.lean`, `Refine/SelfAdjoint.lean`, `Refine/NewtonRoot.lean`, `Refine/Tree.lean`, `Refine/TreeNode.lean`, `Refine/InvSqrt.lean`, `Math/Theorem1.lean` |
| expansion and signer setup | `Refine.DirectSetup.prepare_signerSetup_key` | `Refine/DirectSetup.lean`, `Refine/DirectTables.lean` |
| (1) code = transcript | `Refine.DirectOutput.direct_code_transcript`; statement of clause 1 alone: `Refine.Clause1.theorem5_direct_rust_clause1_holds` | `Refine/DirectOutput.lean`, `Refine/DirectOutputAux.lean`, `Refine/StreamAux.lean` |
| traversal refinement | `Refine.DirectWalkInst.direct_walk_refines_supported_holds` | `Refine/DirectWalk*.lean`, `Refine/FixedBuffers*.lean`, `Refine/FixedLimb*.lean` |
| leaf refinement | `Refine.DirectGroup.descriptor_spec_holds`, `decode_block_spec_holds`, `draw_one_spec_holds`, `draw_pair_spec_holds`, `leafgroup_draw_spec_holds` (statements in `Spec/DirectCode.lean`) | `Refine/DirectGroup.lean` |
| (2) transcript distribution | `Math.DirectCandidate.transcript_clause2` (block distribution `Math.DirectBlockDist.uniform_block_dist_holds`) | `Math/DirectCandidate.lean`, `Math/DirectBlockDist.lean` |
| (3) `Q_direct → V1` | `Math.DirectTransfer.direct_transcript_QdV1_target` with `Math.DirectBlockClosed.block_moment_target_holds`; salt mixtures `Math.DirectRetry` | `Math/DirectTransfer.lean`, `Math/DirectRetry.lean`, `Math/DirectBlock*.lean`, `Math/DirectCellMass.lean`, `Math/DirectEndpoint.lean`, `Math/DirectLeafMoment.lean`, `Cert/DirectMoment.lean`, `Cert/DirectReserve.lean`, `Cert/DirectDecoder.lean`, `Cert/DirectWeight.lean` |
| (3) `V1 → P` | `Math.DirectTree.direct_transcript_V1P` (center error: `Math.CenterError`, Theorem `thm:online-majorant`) | `Math/DirectTree.lean`, `Cert/DirectTreeBound.lean` |
| (4) loss numbers | `Cert.DirectLoss.direct_loss_numbers_holds` | `Cert/DirectLoss.lean` |
| reconstruction exception | `Spec.DirectSigner.noReconException_of_not_bad`, `Math.IntegerReference.distP_bad_le` | `Spec/DirectSigner.lean`, `Math/IntegerReference.lean` |

Numbers of the leaf sampler proved in Lean:

| quantity | Falcon-512 | Falcon-1024 | where |
|---|---|---|---|
| endpoint relative error | `< 2^-48.01` | same | `Math.DirectEndpoint.endpoint_core`, `eps_le_weightEps` (polynomial `|p(r) e^{r ln2/32} − 1| < 2^-53.65`, `Cert.DirectWeight.weightPoly_exp`) |
| endpoint fits its interval | `U ≤ cells·2^70` for all 36 intervals | same | `Math.DirectEndpoint.endpointFits_of_admitted`, `Cert.DirectDecoder.capacity` |
| one-step factor `u` (`A = exp((β−1)u 2^-77)`) | 0.29 | 0.13 | `Cert.DirectMoment` |
| block bound `δ` | `2^-78.769` | `2^-79.873` | `Cert.DirectReserve.deltaR_1880_lt`, `deltaR_3072_lt`; `block_moment_target_holds` |
| `B` at `N = 2^64` | 0.052913 | 0.049233 | `directB` |
| `T` at `N = 2^64` (`X̂_γ < 2^-69.869 / 2^-67.162`) | 0.024676 | 0.161129 | `directT`, `Cert.DirectTreeBound` |
| loss | `< 0.1706152 < 0.171` | `< 0.4473259 < 0.448` | `Cert.DirectLoss.direct_loss_512_sharp`, `direct_loss_1024_sharp` |


## Assumptions for the fixed-attempt results

* SHAKE model. SHAKE256 is not translated. The translation declares its types and functions as eight external declarations (`Generated/TypesExternal.lean`: `shake.Shake256`, `shake.Shake256Reader`; `Generated/FunsExternal.lean`: `shake.Shake256.Insts.CoreDefaultDefault.default`, `shake.Shake256.update`, `shake.Shake256.finalize_xof`, `shake.Shake256Reader.read`, `shake.Shake256Reader.clear`, `signing.xof`). The other functions of `FunsExternal.lean` are definitions with the Rust semantics. `#print axioms` of the main theorem lists these eight declarations and `propext`, `Classical.choice`, `Quot.sound`; `direct_forgery_bound` and `direct_forgery_bound_table` use only the last three. Their behaviour enters only through the hypotheses `XofStreams X` (the signing XOF delivers the stream `X` of the absorbed bytes), `ClearOk` (`Shake256Reader::clear` returns; the cleared reader is not read again) and `ShakeRefines (prepXof X)` (key-expansion SHAKE agrees with `X`), and through `StreamModel` in clause (1).
* The probability model supplies a fresh independent uniform byte stream to each attempt. A computational bound for the concrete SHAKE256 stream generator would also require its distinguishing advantage.
* HashToPoint output words: `hash_to_point` is modelled with a bound `K` on the number of words (`Spec.SignLoop.hashToPoint`); in clause (1) an attempt whose target needs more than `K` words makes the transcript undefined, in clause (2) and in the distributions it counts as a rejected attempt.
* Admitted keys: `KeyDomain.Encoded`, `Matching` and `KeyCond` are hypotheses of the expansion result. See the paper's Corollary 1 for the generator argument. The Rust forgery theorem also assumes the stored-hash equation `storedHash = SHAKE256(encoded public key)[0:64]`; expansion does not check it.
* Regular attempts in clause (1): `AttemptsRegular` (no sampled coordinate with `|z_i| ≥ 18433`); its failure lies in the reconstruction exception `bad` (see above).
* The fixed-attempt forgery results assume fewer than $2^{64}$ attempts in total.
* Ideal security: the corollary `direct_forgery_bound` takes as hypothesis that the integer-reconstruction experiment with the same fresh-salt rule (`Math.IntegerReference.attInt`, the ideal Gaussian path distribution with integer reconstruction) has forgery probability at most `2^-λ`.

## Tools

The tested environment is Linux x86-64 with Python 3, Git, a C toolchain, rustup and elan. Run the commands below in a Bash shell from the artifact root, alongside `implementation/` and `lean/`. Choose a tools directory with room for the Lean and Mathlib caches.

```sh
artifact=$(pwd)
tools_dir=$(mktemp -d)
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
```

The binary bundle supplies Charon `9e193f0317dacc822cc864c1798b117c70dcf7df`, Aeneas `d86aa34c75fd036ac139eb6e65da1cacc5492d0f`, and the Lean backend with a Lake manifest. That manifest pins Mathlib to `9d581dfff2e41de989072ea63abf3daf69311520`.

## Re-extract and compile

```sh
cd "$artifact"
bash lean/scripts/extract.sh
cd "$tools_dir/aeneas/backends/lean"
lake exe cache get
lake build Aeneas
export FALCON_LEAN_BUILD="$artifact/lean/.build"
export FALCON_LEAN_MEM_GB=80
lake env python3 "$artifact/lean/scripts/build.py" FalconQ64
lake env python3 "$artifact/lean/scripts/build.py" FalconQ64 --axioms \
  FalconQ64.Math.SigningQueries.signing_success \
  FalconQ64.Math.SigningQueries.query_forgery_bound \
  FalconQ64.Refine.RustQueries.replies_append_call \
  FalconQ64.Refine.RustQueries.rust_query_forgery_bound \
  FalconQ64.Refine.Theorem5Direct.theorem5_direct_rust_holds \
  FalconQ64.Refine.Theorem5Direct.direct_forgery_bound \
  FalconQ64.Refine.Theorem5Direct.direct_forgery_bound_table \
  FalconQ64.Refine.Theorem5Direct.theorem5_direct_rust_except_irregular_holds \
  FalconQ64.Refine.Theorem5Direct.direct_forgery_bound_with_exception \
  FalconQ64.Refine.RustForgery.rust_forgery_bound \
  FalconQ64.Refine.RustForgery.rust_forgery_bound_of_hash_terminates \
  FalconQ64.Math.HashTermination.ae_hashTerminates_iidByteOracle_atDegree \
  FalconQ64.Math.DirectRegular.transcript_tv_of_agrees \
  FalconQ64.Math.DirectRegular.irregularStreams_le \
  FalconQ64.Refine.Clause1.theorem5_direct_rust_clause1_holds \
  FalconQ64.Refine.DirectOutput.direct_code_transcript \
  FalconQ64.Refine.DirectWalkInst.direct_walk_refines_supported_holds \
  FalconQ64.Refine.Prepare.prepare_key_q64_theorem1 \
  FalconQ64.Refine.Prepare.prepare_key_q64_into_theorem1 \
  FalconQ64.Math.DirectCandidate.transcript_clause2 \
  FalconQ64.Math.DirectBlockClosed.block_moment_target_holds \
  FalconQ64.Cert.DirectLoss.direct_loss_numbers_holds
```

`FalconQ64.lean` imports every module under `FalconQ64/` (directly or through the modules it imports), so `build.py FalconQ64` and `build.py` (no argument) build the same set. The build runs one Lean process at a time. `FALCON_LEAN_MEM_GB` sets the per-process address-space ceiling in GiB. An empty build directory forces recompilation of all project modules. On a machine where Lean cannot create its worker threads under this ceiling, put a wrapper `lean` that calls the real binary with `-j8` in front of `PATH`.

Witness generators of the certificates (Python; they only produce the integers that the Lean kernel checks with `decide +kernel`, no verdict is trusted): `scripts/direct/gen_moment.py` (partition trees of `Cert/DirectMoment.lean`), `gen_reserve.py` (`Cert/DirectReserve.lean`), `gen_decoder.py` (decoder tables of `Cert/DirectDecoder.lean`), `polycert.py` (`Cert/DirectWeight.lean`), `loss_cert.py` (`Cert/DirectLoss.lean`). `scripts/twiddle126.py` writes and checks the packed literal of the rotation table `TWIDDLE126` in `Generated/FunsExternal.lean` (a nested literal of the Rust table is too large to elaborate). The Python mirror of the leaf and fixed-attempt loss formulas is `checks/kernels/samplerzac.py`; the tree comparison is `checks/kernels/direct_tree.py`, which reads the certified constants of `Cert/Online.lean`.
