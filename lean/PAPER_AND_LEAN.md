# From the paper to the Lean proofs

The tables use the theorem numbers of the full version of *SamplerZAC*. In the [preliminary version](https://github.com/sunyeop/falcon-q64-artifact/blob/main/paper/falcon_preliminary.pdf), Theorem 1 (key expansion) and Theorem 2 (forgery bound) correspond to Theorems 1 and 4 below.

| Paper statement | What the proof establishes | Lean entry point |
|---|---|---|
| Theorem 1: key expansion | A correctly encoded key satisfying the stated key conditions expands successfully. The Rust refinement covers both allocating and caller-buffer interfaces, with their input and storage preconditions. | [`theorem1`](FalconQ64/Math/Theorem1.lean), [`prepare_key_q64_theorem1` and `prepare_key_q64_into_theorem1`](FalconQ64/Refine/Prepare.lean) |
| Theorem 2: accumulated center error | For an admitted key, the quadratic bound holds for every target and integer sampling history. | [`center_error_every_history`](FalconQ64/Math/CenterError.lean) |
| Theorem 3: sequential Gaussian sampling | The likelihood-moment bound permits the next Gaussian parameters to depend on the prefix. Its application to the Falcon tree supplies the parameters and verifies the hypotheses. | [`bounded_adaptive_moment_common_tail`](FalconQ64/Math/BoundedAdaptive.lean), [Falcon tree comparison](FalconQ64/Math/DirectTree.lean) |
| Theorem 4: forgery bound | A bound on ideal forgery probability implies the stated bound for the specification with fresh salts, independent uniform attempt streams and fewer than \(2^{64}\) candidate attempts. | [`direct_forgery_bound`](FalconQ64/Refine/Theorem5Direct.lean), [numerical loss bounds](FalconQ64/Cert/DirectLoss.lean) |
| Theorem 5: specification and call outputs | For each completed call, `sign_in_domain` returns the specification result outside the irregular event under the bounded `HashToPoint` and stream-matching hypotheses. The next request may use preceding signatures and failures. The other clauses concern the specification distribution, divergence and loss. | [`theorem5_direct_rust_except_irregular_holds`, `theorem5_direct_rust_holds`](FalconQ64/Refine/Theorem5Direct.lean) |
| §8: Rust attempt transcript | The forgery bound applies to translated attempts supplied with independent streams. Next requests may also depend on attempt counts of completed calls. Reached target hashes must terminate; there is no common hash-word limit. | [`rust_forgery_bound` and `rust_forgery_bound_of_hash_terminates`](FalconQ64/Refine/RustForgery.lean) |
| §8: ideal target hash | With probability one all finite queries terminate at the specified degree. This concerns `HashToPoint`, not eventual success of signing retries. | [`ae_hashTerminates_iidByteOracle_atDegree`](FalconQ64/Math/HashTermination.lean) |

### Supporting results

| Paper statement | Where to look |
|---|---|
| Proposition 1: precision at an internal node | [Quotient rounding and rounded child bounds](FalconQ64/Math/TreeNode.lean) |
| Corollary 1: generated keys | The paper derives the input conditions of Theorem 1 from the key-generation tests under the stated arithmetic assumptions; the [generator checks](https://github.com/sunyeop/falcon-q64-artifact/tree/b43f951d2d7a1a4558ce78404995250922d6dec3/checks/generators) accompany this argument. The Rust expansion theorem starts from an admitted key, not from execution of a key generator. |
| Proposition 2: shared reserve | [`block_moment_target_holds`](FalconQ64/Math/DirectBlockClosed.lean) and the [reserve recurrence certificate](FalconQ64/Cert/DirectReserve.lean) |
| Lemma 1: event probabilities | [`event_transfer`](FalconQ64/Math/RenyiPath.lean) and [composition over experiments](FalconQ64/Math/EventTransfer.lean) |
| Lemma 2: tree sensitivity | [Sensitivity of the diagonal recursion](FalconQ64/Math/Sensitivity.lean) |
| Lemma 3: discrete Gaussian moments | [`discrete_gaussian_moment_bounds`](FalconQ64/Math/GaussianMoments.lean) |

For build commands, theorem hypotheses and the axiom checks, see the [proof README](README.md). The [implementation artifact](https://github.com/sunyeop/falcon-q64-artifact) contains the C timings and C/Rust differential tests; the Lean translation is of Rust.
