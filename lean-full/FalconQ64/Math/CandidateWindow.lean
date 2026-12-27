/-
A draw sees a history determined by the earlier blocks and an independent
current block, even if later bytes and later outputs are present on the tape.
The current block law can therefore be conditioned on the whole prior path.
-/
import FalconQ64.Math.CandidateStream

set_option autoImplicit false

namespace FalconQ64.Math.CandidateWindow

open FalconQ64.Spec
open FalconQ64.Spec.DirectGroup (uniformPMF)
open FalconQ64.Math.CandidateStream (Block runBlocks runBlocks_snoc readBytes
  ofList_append streamDist_block)
open FalconQ64.Math.DirectCandidate (streamDist_add)
open FalconQ64.Math.DirectTransfer (bind_congr_support)
open scoped ENNReal

variable {bytes : ℕ} (f : List ℤ → Block bytes → List ℤ)

theorem run_append (k : ℕ) (H : List ℤ) (u w : List ℕ) (hu : bytes*k ≤ u.length) :
    runBlocks f k H (u ++ w) = runBlocks f k H u := by
  induction k generalizing H u with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ] at hu
    rw [runBlocks, runBlocks, ofList_append u w (by omega), List.drop_append_of_le_length (by omega)]
    exact ih _ _ (by rw [List.length_drop]; omega)

theorem run_length (p : ℕ) (h : ∀ H b, (f H b).length = p) (k : ℕ) (u : List ℕ) :
    (runBlocks f k [] u).length = p * k := by
  induction k with
  | zero => simp [runBlocks]
  | succ k ih => rw [runBlocks_snoc, List.length_append, ih, h, Nat.mul_succ]

theorem run_take (p : ℕ) (h : ∀ H b, (f H b).length = p) (k B j : ℕ)
    (hk : k+1 ≤ B) (hj : j ≤ p) (u : List ℕ) :
    (runBlocks f B [] u).take (p*k+j) = runBlocks f k [] u ++
      (f (runBlocks f k [] u) (readBytes bytes (u.drop (bytes*k)))).take j := by
  induction B with
  | zero => omega
  | succ B ih =>
    rw [runBlocks_snoc]
    by_cases hb : B = k
    · subst B
      rw [← run_length f p h k u, List.take_length_add_append]
    · rw [List.take_append_of_le_length]
      · exact ih (by omega)
      · rw [run_length f p h]
        have hh := Nat.mul_le_mul_left p (show k+1 ≤ B by omega)
        rw [Nat.mul_succ] at hh
        omega

theorem window_dist {α : Type} (k len : ℕ) (h : bytes*(k+1) ≤ len)
    (g : List ℤ → Block bytes → α) :
    (streamDist len).map (fun u => g (runBlocks f k [] u) (readBytes bytes (u.drop (bytes*k)))) =
      ((streamDist (bytes*k)).map (runBlocks f k [])).bind fun H =>
        (uniformPMF (Block bytes)).map (g H) := by
  let r := len-bytes*(k+1)
  have he : len = bytes*k+(bytes+r) := by
    dsimp only [r]; rw [Nat.mul_succ] at h ⊢; omega
  rw [he, streamDist_add, PMF.map_bind, PMF.bind_map]
  refine bind_congr_support _ _ _ fun u hu => ?_
  have hu' := (StreamWalk.streamDist_support_length _ _ hu).1
  rw [PMF.map_comp, streamDist_add, PMF.map_bind, Function.comp_apply, ← streamDist_block, PMF.map_comp]
  conv_rhs => rw [← PMF.bind_pure_comp]
  refine bind_congr_support _ _ _ fun v hv => ?_
  have hv' := (StreamWalk.streamDist_support_length _ _ hv).1
  rw [PMF.map_comp]
  have e : (fun t => g (runBlocks f k [] t) (readBytes bytes (t.drop (bytes*k)))) ∘
      (u ++ ·) ∘ (v ++ ·) = fun _ => g (runBlocks f k [] u) (readBytes bytes v) := by
    funext w
    simp only [Function.comp_apply]
    rw [run_append f k [] u (v ++ w) hu'.ge, List.drop_left' hu', ofList_append v w hv'.ge]
  rw [Function.comp_assoc, e]
  exact StreamWalk.map_const' _ _

/-- A factor that is independent of the preceding blocks survives the
average over all possible adaptive histories. -/
theorem window_factor {α β : Type} (k len : ℕ) (h : bytes*(k+1) ≤ len)
    (g : List ℤ → Block bytes → α) (q : List ℤ → Block bytes → β)
    (a : α) (b : β) (c : ℝ≥0∞)
    (hc : ∀ H, (uniformPMF (Block bytes)).map (g H) a =
        (uniformPMF (Block bytes)).map (q H) b * c) :
    (streamDist len).map (fun u => g (runBlocks f k [] u) (readBytes bytes (u.drop (bytes*k)))) a =
      (streamDist len).map (fun u => q (runBlocks f k [] u) (readBytes bytes (u.drop (bytes*k)))) b * c := by
  rw [window_dist f k len h g, window_dist f k len h q, PMF.bind_apply, PMF.bind_apply,
    ← ENNReal.tsum_mul_right]
  exact tsum_congr fun H => by rw [hc, mul_assoc]

end FalconQ64.Math.CandidateWindow
