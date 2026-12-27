/-
The ideal signer and the two modular procedures share a public
acceptance relation. The salt is recovered from the reported string.
This does not use correctness of any external verifier.
-/
import FalconQ64.Math.FullAccepted
import FalconQ64.Math.FullTransferTape

set_option autoImplicit false

namespace FalconQ64.Math.FullAccepted

open FalconQ64.Spec FalconQ64.Spec.Output FalconQ64.Spec.PathDist
open FalconQ64.Spec.KeyDomain (Poly logn nttSlot)
open FalconQ64.Spec.SignAttempt (SignTarget candidateMap)
open FalconQ64.Spec.DirectSigner (signTargetAt saltLen)
open FalconQ64.Spec.SignLoop (hashToPointUnbounded)
open FalconQ64.Math.QueryRetry.Decoder (ofTarget range_ofTarget)
open FalconQ64.Math.FullIdeal (Xof Basis Encodes)
open FalconQ64.Math.FullRegular (Variant run attemptOut)

variable {n : ℕ}

/-- The public checks use the same public polynomial on the two sides.
The transmitted body must be the canonical padded encoding. -/
def Valid (h : Fin n → ZMod 12289) (X : Xof) (M sig : List ℕ) : Prop :=
  let r := (sig.drop 1).take saltLen
  sig.length = sigLength (Storage.degreeOf (logn n)) ∧ (∀ b ∈ sig, b < 256) ∧
  r.length = 40 ∧ ∃ c : Fin n → Fin 12289,
    hashToPointUnbounded n (X (r ++ M)) = some (ofTarget c) ∧ Encodes h c r sig

private theorem body_bytes (s : List ℤ) (L : ℕ) :
    ∀ x ∈ encodePaper s L, x < 256 := by
  intro x hx
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
  refine lt_of_le_of_lt (Finset.sum_le_sum (g := fun k => 2^k) ?_) ?_
  · intro i _
    cases (s.flatMap coeffBits).getD (8*j+i) false <;> simp
  · norm_num [Finset.sum_range_succ]

theorem valid_of_encoding (hn : n = 512 ∨ n = 1024) {X : Xof} {M sig r : List ℕ}
    {h : Fin n → ZMod 12289} {c : Fin n → Fin 12289}
    (hr : r.length = saltLen) (hb : ∀ b ∈ r, b < 256)
    (hx : hashToPointUnbounded n (X (r ++ M)) = some (ofTarget c))
    (he : Encodes h c r sig) : Valid h X M sig := by
  obtain ⟨s₂, hg, eq⟩ := he
  let deg := Storage.degreeOf (logn n)
  have htag : sigHeader (logn n) < 256 := by rcases hn with rfl | rfl <;> decide
  have hlen : 40 + encCapacity deg + 1 = sigLength deg := by cases deg <;> rfl
  subst sig
  have ht : ((sigHeader (logn n) :: r ++ encodePaper (List.ofFn s₂) (encCapacity deg)).drop 1).take
      saltLen = r := by
    change (r ++ _).take saltLen = r
    rw [← hr, List.take_left]
  dsimp only [Valid]
  rw [ht]
  refine ⟨?_, ?_, hr, c, hx, s₂, hg, rfl⟩
  · change (_ :: (r ++ encodePaper (List.ofFn s₂) (encCapacity deg))).length = _
    simp only [List.length_cons, List.length_append, hr, encodePaper, packBits,
      List.length_map, List.length_range]
    exact hlen
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact htag
    rcases List.mem_append.mp hy with hy | hy
    · exact hb y hy
    · exact body_bytes _ _ _ hy

private theorem hash_canonical {xs : List ℕ} {f : ℕ → ℕ}
    (he : hashToPointUnbounded n f = some xs) :
    ∃ c : Fin n → Fin 12289, ofTarget c = xs := by
  obtain ⟨k, hk⟩ := SignLoop.hashToPointUnbounded_some_iff.mp he
  exact range_ofTarget n xs (SignLoop.hashToPoint_range _ _ _ _ hk)

theorem ideal (hn : n = 512 ∨ n = 1024) {b : Basis n} {h : Fin n → ZMod 12289}
    (hh : b.PublicEquations h) (X : Xof) (M sig : List ℕ)
    (ha : CandidateOutcome.accept sig ∈ (b.attempt X M).support) :
    Valid h X M sig := by
  obtain ⟨r, hr, hs⟩ := (PMF.mem_support_bind_iff _ _ _).mp ha
  obtain ⟨hl, hb⟩ := StreamWalk.streamDist_support_length _ _ hr
  split at hs
  · simp at hs
  · rename_i xs hx
    obtain ⟨c, rfl⟩ := hash_canonical hx
    rw [FullIdeal.point_ofTarget] at hs
    exact valid_of_encoding hn hl hb hx (hh.atPoint r c sig hs)

private theorem path_witness (v : Variant) (S : Walk.Tables) (t : Storage.ExpandedKey)
    (st : SignTarget) (tape sig : List ℕ)
    (ha : DirectCandidate.attemptOutcome (run v S t st tape) = .accept sig) :
    ∃ zs, candidateMap S t st zs = .accept sig := by
  cases v <;> simp only [run, DirectSigner.directStreamAttempt,
    IndependentSigner.directStreamAttempt] at ha <;> split at ha
  all_goals first | exact ⟨_, ha⟩ | cases ha

theorem fixed (v : Variant) (S : Walk.Tables) (k : ForgeryBound.ReturnedKey n)
    (h : Fin n → ZMod 12289) (hh : ∀ i, (k.h i : ZMod 12289) = nttSlot n h i)
    (X : Xof) (M z sig : List ℕ) (hl : saltLen ≤ z.length)
    (hb : ∀ b ∈ z.take saltLen, b < 256)
    (ha : attemptOut v S k.t
      (fun r => (hashToPointUnbounded k.t.n (X (r ++ M))).map (signTargetAt k.t r)) z =
        .accept sig) : Valid h X M sig := by
  let r := z.take saltLen
  have hr : r.length = saltLen := by rw [List.length_take, Nat.min_eq_left hl]
  have hn := k.setup.key.deg
  unfold attemptOut CandidateStream.attemptOut at ha
  rw [CandidateDist.tn_eq k.setup] at ha
  cases hx : hashToPointUnbounded n (X (r ++ M)) with
  | none =>
    simp only [r] at hx
    simp [hx] at ha
  | some xs =>
    obtain ⟨c, rfl⟩ := hash_canonical hx
    have ht : (ofTarget c).map (fun x : ℕ => (x : ℤ)) = List.ofFn (GateEvents.cPoly c) := by
      rw [ofTarget, List.map_ofFn]
      rfl
    apply valid_of_encoding hn hr hb hx
    simp only [r] at hx
    simp only [hx, Option.map_some] at ha
    obtain ⟨zs, hz⟩ := path_witness v S k.t (signTargetAt k.t r (ofTarget c)) _ sig ha
    unfold candidateMap at hz
    simp only [signTargetAt, ht] at hz
    exact candidate_encodes hn k.t k.setup.logn_eq k.h k.setup.matching.canonical
      k.setup.guarantee.h_eq h hh c r sig _ _ _ hz

end FalconQ64.Math.FullAccepted
