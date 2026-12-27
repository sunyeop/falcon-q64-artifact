/-
Observable conditional laws for independent80, including the complete
translated sample_pair. The visible history contains every prior virtual
integer and its current center. There is no residual count to expose.
-/
import FalconQ64.Refine.CandidateWalk

set_option autoImplicit false

namespace FalconQ64.Refine.CandidateVisible

open Aeneas Aeneas.Std Result
open falcon_scalar FalconQ64.Spec
open FalconQ64.Spec.DirectSigner (directCodeTables)
open FalconQ64.Spec.IndependentSigner (directStreamLen)
open FalconQ64.Spec.KeyDomain (Poly)
open FalconQ64.Spec.DirectGroup (uniformPMF)
open FalconQ64.Spec.IndependentGroup (pack80)
open FalconQ64.Math.CandidateDist (fxCenter)
open FalconQ64.Math.IndependentCandidate (linearTape80 prior80 prior_observation_input)
open FalconQ64.Math.DirectBlockDist (uniformPMF_apply uniformPMF_map_equiv uniformPMF_map_fst)
open FalconQ64.Refine.CandidateWalk (Tapes distribution inputView input_law execute execute_eq)
open FalconQ64.Refine.CandidateWord (Prior Sample Low seen low)
open FalconQ64.Refine.CandidateInputs (joint_apply)
open FalconQ64.Refine.WalkTotal (Input)
open scoped ENNReal

abbrev High := Fin (2^16)
abbrev Visible := Prior × High
abbrev visible := seen

variable {xof : Expand.Xof} {tabs : Expand.Tables} {P : ℕ → ℤ}
  {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n} {h : Fin n → ℕ}
  {t : Storage.ExpandedKey} {Ω : Type}
  (hs : Math.SignerSetup xof tabs P directCodeTables compact raw f g F G h t)
  (I : Input t) (src : Tapes Ω t) (i : Fin (2 * t.n))

theorem input_given_history (y : Prior)
    (hy : (distribution hs I src i).map (inputView I i (fun z _ => z)) (ok y) ≠ 0) (a : Sample) :
    (distribution hs I src i).map (inputView I i Prod.mk) (ok (y,a)) /
      (distribution hs I src i).map (inputView I i (fun z _ => z)) (ok y) =
        ((2 : ℝ≥0∞) ^ 80)⁻¹ := by
  rw [input_law] at hy
  rw [input_law, input_law]
  exact CandidateInputs.input_given_history hs I.target (src.source I) i y hy a

theorem prefix_given_history (y : Prior)
    (hy : (distribution hs I src i).map (inputView I i (fun z _ => z)) (ok y) ≠ 0) (a : High) :
    (distribution hs I src i).map (inputView I i visible) (ok (y,a)) /
      (distribution hs I src i).map (inputView I i (fun z _ => z)) (ok y) =
        ((2 : ℝ≥0∞) ^ 16)⁻¹ := by
  classical
  rw [input_law, joint_apply] at hy
  rw [input_law, input_law, joint_apply, joint_apply]
  let p := streamDist (directStreamLen t.n)
  let obs := prior80 directCodeTables t I.target i
  let x := fun u => linearTape80 (2 * t.n) u i
  have hp : p.map (fun u => seen (obs u) (x u)) =
      (p.map obs).bind fun z => (uniformPMF High).map (Prod.mk z) := by
    have h : p.map (fun u => (obs u, x u)) =
        (p.map obs).bind fun z => (uniformPMF Sample).map (Prod.mk z) :=
      prior_observation_input directCodeTables t I.target (CandidateReader.degree hs) i
        (fun zs => (zs, fxCenter directCodeTables t I.target zs))
    let view : Prior × Sample → Visible := fun v => seen v.1 v.2
    change p.map (view ∘ fun u => (obs u,x u)) = _
    rw [← PMF.map_comp, h, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun z => ?_)
    rw [PMF.map_comp]
    change (uniformPMF Sample).map ((Prod.mk z ∘ Prod.fst) ∘ pack80.symm) = _
    rw [← PMF.map_comp, uniformPMF_map_equiv, ← PMF.map_comp, uniformPMF_map_fst]
  have hm : ((p.map obs).bind fun z => (uniformPMF High).map (Prod.mk z)) (y,a) =
      p.map obs y * ((2 : ℝ≥0∞) ^ 16)⁻¹ := by
    generalize p.map obs = q
    rw [PMF.bind_apply, tsum_eq_single y, PMF.map_apply, tsum_eq_single a]
    · rw [ite_eq_left rfl, uniformPMF_apply]
      simp only [High, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    · intro b hb; simp [Ne.symm hb]
    · intro z hz
      rw [PMF.map_apply]
      have h : ∀ b, (y,a) ≠ (z,b) := fun _ e => hz (Prod.mk.inj e).1.symm
      simp [h]
  change p.map obs y ≠ 0 at hy
  change p.map (fun u => seen (obs u) (x u)) (y,a) / p.map obs y = _
  rw [hp, hm, mul_comm, div_eq_mul_inv, mul_assoc, ENNReal.mul_inv_cancel hy (PMF.apply_ne_top _ _),
    mul_one]

theorem low_given_visible_prefix (y : Visible)
    (hy : (distribution hs I src i).map (inputView I i visible) (ok y) ≠ 0) (a : Low) :
    (distribution hs I src i).map (inputView I i (fun z w => (visible z w, low w))) (ok (y,a)) /
      (distribution hs I src i).map (inputView I i visible) (ok y) =
        ((2 : ℝ≥0∞) ^ 64)⁻¹ := by
  rw [input_law] at hy
  rw [input_law, input_law]
  exact CandidateInputs.low_given_prefix hs I.target (src.source I) i y hy a

/-- The vector uses one common immutable initial reader. Replaying
the selected observer neither advances that reader nor conditions on the
success of the returned range flag. -/
theorem inputs_product (x : Fin (2 * t.n) → Sample) :
    src.law.map (fun ω j => inputView I j (fun _ w => w) (execute hs I j (src.reader ω)))
      (fun j => ok (x j)) = ∏ j : Fin (2 * t.n), uniformPMF Sample (x j) := by
  rw [← CandidateInputs.wordAt_product hs I.target (src.source I) x]
  apply congrArg (fun p : PMF (Fin (2 * t.n) → Result Sample) => p (fun j => ok (x j)))
  unfold PMF.map
  refine Math.DirectTransfer.bind_congr_support _ _ _ fun ω hω => ?_
  apply congrArg PMF.pure
  funext j
  have hu := (src.source I).length ω hω
  have hr := src.delivers ω hω
  have hg := (src.source I).logn ω hω
  dsimp only
  erw [execute_eq hs I j _ _ _ hu hr, inputView, bind_ok,
    CandidateWord.read hs I.target j _ _ _ _ hg hr hu]
  rfl

end FalconQ64.Refine.CandidateVisible
