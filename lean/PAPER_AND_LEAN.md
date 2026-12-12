# From the paper to the Lean proofs

The [preliminary paper](https://github.com/sunyeop/falcon-q64-artifact/blob/main/paper/falcon_preliminary.pdf) gives sufficient conditions for key expansion in Theorem 1 and bounds the forgery probability for adaptive signing queries in Theorem 2. Each call counts as one query, including a call that returns failure.

## Signing queries

A call taking $J$ attempts returns the signature or failure and $J-1$ retries. The adversary can use both to choose its next query. The same rule applies to the ideal and fixed-point signers.

| Result | What the proof establishes | Lean entry point |
|---|---|---|
| Signing success and retries | The conditional retry probability is at most 0.0022. The mean number of attempts is below 1.00221 and the checked call fails with probability below $2^{-868}$. | [signing_success](FalconQ64/Math/SigningQueries.lean), [CallTail.mean](FalconQ64/Math/QueryRetry.lean), [checkedCall_failure](FalconQ64/Math/QueryArithmetic.lean) |
| Preliminary Theorem 2, forgery bound for signing queries | For up to $2^{64}$ adaptive queries, the loss relative to the ideal experiment is at most 0.171 or 0.448 bits over the respective ranges of ideal security levels. | [query_forgery_bound](FalconQ64/Math/SigningQueries.lean), [loss certificates](FalconQ64/Cert/QueryLoss.lean) |
| Translated Rust attempts | The same query bound includes the probability of disagreement with the specification. The oracle reports a retry count for each completed call. | [rust_query_forgery_bound and replies_append_call](FalconQ64/Refine/RustQueries.lean) |

The [uniform-target proof](FalconQ64/Math/QueryUniform.lean) combines [coset averaging](FalconQ64/Math/QueryGeometry.lean), the [coefficient and encoding tests](FalconQ64/Math/QueryCap.lean) and the [norm tail](FalconQ64/Math/QueryNorm.lean). The [per-target comparison](FalconQ64/Math/QueryTV.lean) and the [PRF assumption for the salted hash](FalconQ64/Math/QueryHash.lean) transfer the bound to a fixed message representative. The [adaptive retry bound](FalconQ64/Math/QueryTail.lean) controls the number of attempts needed to answer the queries.

## Key expansion and supporting results

Theorem 1 below has the same number in the preliminary and full versions. The other theorem and lemma numbers in this section refer to the full version.

| Paper statement | What the proof establishes | Lean entry point |
|---|---|---|
| Theorem 1: key expansion | A correctly encoded key satisfying the stated key conditions expands successfully. The Rust refinement covers both allocating and caller-buffer interfaces, with their input and storage preconditions. | [`theorem1`](FalconQ64/Math/Theorem1.lean), [`prepare_key_q64_theorem1` and `prepare_key_q64_into_theorem1`](FalconQ64/Refine/Prepare.lean) |
| Theorem 2: accumulated center error | For an admitted key, the quadratic bound holds for every target and integer sampling history. | [`center_error_every_history`](FalconQ64/Math/CenterError.lean) |
| Theorem 3: sequential Gaussian sampling | The likelihood-moment bound permits the next Gaussian parameters to depend on the prefix. Its application to the Falcon tree supplies the parameters and verifies the hypotheses. | [`bounded_adaptive_moment_common_tail`](FalconQ64/Math/BoundedAdaptive.lean), [Falcon tree comparison](FalconQ64/Math/DirectTree.lean) |
| Fixed-attempt comparison | A bound on ideal forgery probability implies the stated bound for the specification with fresh salts, independent uniform attempt streams and fewer than \(2^{64}\) candidate attempts. | [`direct_forgery_bound`](FalconQ64/Refine/Theorem5Direct.lean), [numerical loss bounds](FalconQ64/Cert/DirectLoss.lean) |
| Specification and Rust call outputs | For each completed call, `sign_in_domain` returns the specification result outside the irregular event under the bounded `HashToPoint` and stream-matching hypotheses. The next request may use preceding signatures and failures. The other clauses concern the specification distribution, divergence and loss. | [`theorem5_direct_rust_except_irregular_holds`, `theorem5_direct_rust_holds`](FalconQ64/Refine/Theorem5Direct.lean) |
| Rust transcript for a fixed number of attempts | The forgery bound applies to translated attempts supplied with independent streams. Next requests may also depend on attempt counts of completed calls. Reached target hashes must terminate; there is no common hash-word limit. | [`rust_forgery_bound` and `rust_forgery_bound_of_hash_terminates`](FalconQ64/Refine/RustForgery.lean) |
| Ideal target hash | With probability one all finite queries terminate at the specified degree. The signing loop uses the separate retry estimate above. | [`ae_hashTerminates_iidByteOracle_atDegree`](FalconQ64/Math/HashTermination.lean) |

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
