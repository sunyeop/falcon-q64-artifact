/-
Byte streams, the message representative and hedged seed of a signing call, the hashed point and
the centred target products, and the result type of a candidate attempt.

Paper: `signing.tex` Algorithm `alg:sign`: the line computing `mu` and the hedged seed `w`,
`HashToPoint(salt ‖ mu)` and the centred `(a₀, a₁)` of each attempt; `gates.tex` Section
`sec:signing-encodings` (byte encodings, `HashToPoint`: little-endian 16-bit words, words of at
least `5q = 61445` discarded, the others reduced modulo `q`).
Rust: `signing/mod.rs`: `xof`, `sign_in_domain` (`mu`, `hedged`), `hash_to_point` (136-byte
blocks of the reader, 16-bit words, repeated subtraction of `q`; refined against `hashToPoint` in
`Refine.StreamAux.hash_to_point_spec`), `signing_centers`.
The per-attempt rule (attempt `a` reads `SHAKE(hedged ‖ LEB128(a))`: salt first, then the sampler
bytes; fresh salt, target and centers per attempt, `ln:retry`) is modelled in
`Spec/DirectModel.lean` (`attemptStream`, `attemptTarget`).

Model. SHAKE is a model parameter: `X : List ℕ → ℕ → ℕ` maps the absorbed bytes to the output byte
stream. Nothing here says anything about `X`; the Refine statements take the hypothesis that the
extracted SHAKE calls return prefixes of `X` (`Spec.DirectSigner.XofStreams`), and the probability
statements take the hypothesis that the pseudorandom streams of the attempts are independent and uniform.
-/
import FalconQ64.Spec.Output
import FalconQ64.Spec.Storage

namespace FalconQ64.Spec.SignLoop

open FalconQ64.Spec.Output (CandidateOutcome)

/-! ## Byte streams, message representative, salt and target -/

/-- The first `L` bytes of a byte stream. -/
def prefixBytes (f : ℕ → ℕ) (L : ℕ) : List ℕ := (List.range L).map f

/-- The stream after its first `k` bytes. -/
def dropStream (f : ℕ → ℕ) (k : ℕ) : ℕ → ℕ := fun i => f (k + i)

/-- The inputs of a signing call: the stored public-key hash (64 bytes) and private seed
(40 bytes) of the expanded key, the context, the message, the caller's entropy and the domain. -/
structure SignInput where
  hashPub : List ℕ
  hashFg : List ℕ
  ctx : List ℕ
  msg : List ℕ
  entropy : List ℕ
  domain : List ℕ

/-- `mu = SHAKE(hashed_public ‖ [0, |ctx|] ‖ ctx ‖ msg)`, 64 bytes (only when
`|ctx| < 256`; otherwise `u8::try_from` makes the call return `None`). -/
def SignInput.mu (X : List ℕ → ℕ → ℕ) (I : SignInput) : List ℕ :=
  prefixBytes (X (I.hashPub ++ [0, I.ctx.length] ++ I.ctx ++ I.msg)) 64

/-- `hedged = SHAKE(domain ‖ hashed_fg ‖ mu ‖ entropy)`, 40 bytes (`w` of Algorithm `alg:sign`). -/
def SignInput.hedged (X : List ℕ → ℕ → ℕ) (I : SignInput) : List ℕ :=
  prefixBytes (X (I.domain ++ I.hashFg ++ I.mu X ++ I.entropy)) 40

/-- Little-endian 16-bit words of a byte list (pairs; a trailing odd byte is dropped). -/
def leWords : List ℕ → List ℕ
  | b0 :: b1 :: rest => (b0 + 256 * b1) :: leWords rest
  | _ => []

/-- The acceptance bound of `hash_to_point`: `5 q = 61445`. -/
def hashBound : ℕ := 5 * 12289

/-- The accepted target coefficients of a byte list: words `< 5q`, reduced modulo `q`. -/
def hashCoeffs (bytes : List ℕ) : List ℕ :=
  ((leWords bytes).filter (fun v => decide (v < hashBound))).map (· % 12289)

/-- `hash_to_point` when `K` words of the stream suffice: the first `n` accepted
coefficients, or `none` if fewer than `n` of the first `K` words are accepted. -/
def hashToPoint (n K : ℕ) (f : ℕ → ℕ) : Option (List ℕ) :=
  let c := hashCoeffs (prefixBytes f (2 * K))
  if n ≤ c.length then some (c.take n) else none

/-- The centred target products `(cf, ncf) = (cent_q(c f), cent_q(−c F))` as the code
computes them (`signing_centers` on the transforms that `from_prepared` stores). -/
def signCenters (t : Storage.ExpandedKey) (c : List ℕ) : List ℤ × List ℤ :=
  let tw := Output.targetWords (c.map fun x : ℕ => (x : ℤ))
  (Output.signingCenters tw (Output.keyWordsQ t.f), Output.signingCenters tw (Output.negKeyWordsQ t.bigF))

/-! ## Attempt results -/

/-- Result of a candidate attempt on the state `σ`: an outcome of the output map with the unread
state, a stop (the call ends), or no verdict (statements exclude it). -/
inductive Attempt (σ : Type) where
  | done (o : CandidateOutcome) (rest : σ)
  | stop
  | stuck

variable {σ : Type} (attempt : σ → Attempt σ)

/-! ### Byte streams -/

theorem prefixBytes_add (f : ℕ → ℕ) (a b : ℕ) :
    prefixBytes f (a + b) = prefixBytes f a ++ prefixBytes (dropStream f a) b := by
  unfold prefixBytes dropStream
  rw [List.range_add, List.map_append, List.map_map]
  rfl

theorem prefixBytes_length (f : ℕ → ℕ) (L : ℕ) : (prefixBytes f L).length = L := by
  simp [prefixBytes]

theorem leWords_append : ∀ (a l : List ℕ), a.length % 2 = 0 →
    leWords (a ++ l) = leWords a ++ leWords l
  | [], l, _ => rfl
  | [x], l, h => by simp at h
  | b0 :: b1 :: rest, l, h => by
    have : rest.length % 2 = 0 := by simp at h; omega
    simp only [List.cons_append, leWords, leWords_append rest l this, List.cons_append]

theorem hashCoeffs_append (a l : List ℕ) (h : a.length % 2 = 0) :
    hashCoeffs (a ++ l) = hashCoeffs a ++ hashCoeffs l := by
  simp [hashCoeffs, leWords_append a l h]

theorem hashCoeffs_mono (f : ℕ → ℕ) (K d : ℕ) :
    ∃ e, hashCoeffs (prefixBytes f (2 * (K + d))) = hashCoeffs (prefixBytes f (2 * K)) ++ e := by
  rw [show 2 * (K + d) = 2 * K + 2 * d by omega, prefixBytes_add,
    hashCoeffs_append _ _ (by rw [prefixBytes_length]; omega)]
  exact ⟨_, rfl⟩

/-- The target coefficients lie in `[0, q)` and there are `n` of them. -/
theorem hashToPoint_range (n K : ℕ) (f : ℕ → ℕ) (c : List ℕ) (h : hashToPoint n K f = some c) :
    c.length = n ∧ ∀ x ∈ c, x < 12289 := by
  unfold hashToPoint at h
  simp only at h
  split_ifs at h with hn
  cases h
  refine ⟨by rw [List.length_take]; omega, fun x hx => ?_⟩
  have hx' := List.mem_of_mem_take hx
  simp only [hashCoeffs, List.mem_map] at hx'
  obtain ⟨v, -, rfl⟩ := hx'
  exact Nat.mod_lt _ (by omega)

end FalconQ64.Spec.SignLoop
