/-
Appendix B.3 on the public constants of the two Rust profiles.
The existing certificate remains available. The added statements relate
the returned arrays and signing words to the explicit angle formula, the
axis test, the slope and the exact rounding of all three coefficients.
-/
import FalconQ64.Math.FullProjection
import FalconQ64.Refine.FullProjectionTables
import FalconQ64.Refine.FullExpansion

set_option autoImplicit false

open Aeneas Aeneas.Std Result

namespace FalconQ64.Refine.FullExpansion

open falcon_scalar
open FalconQ64.Cert.FullProjection
open FalconQ64.Math.FullProjection
open FalconQ64.Spec.DirectSigner (directCodeTables)
open FalconQ64.Refine.Prepare (codeTables)

/-- The original numerical assumptions and the full B.3 statements are
certified on the same tables. No key or external stream is needed. -/
theorem code_certified_projection :
    Math.FullExpansion.CertifiedTables codeTables Tree.projectionTable directCodeTables ∧
    Certificate codeTables.twiddle Tree.projectionTable codeTables.phase directCodeTables := by
  exact ⟨code_certified, Tree.phase_projection⟩

noncomputable def phaseAt (i : ℕ) : ℤ := (Tree.phaseArr.val.getD i 0#i128).val
noncomputable def rotationAt (i : ℕ) : ℤ × ℤ :=
  (Spectrum.tblGet Spectrum.tbl64 i 0, Spectrum.tblGet Spectrum.tbl64 i 1)

private theorem index_word (i : ℕ) (hi : i < 512) : ∃ x : Std.Usize, x.val = i := by
  refine ⟨⟨BitVec.ofNat _ i⟩, ?_⟩
  show (BitVec.ofNat UScalarTy.Usize.numBits i).toNat = i
  rw [BitVec.toNat_ofNat, UScalarTy.Usize_numBits_eq]
  apply Nat.mod_eq_of_lt
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega

/-- The actual calls to the quarter-wave accessor, including the case
where both coordinates use the one word at degree four. -/
def SigningRotation (a j : ℕ) : Prop :=
  let r := (j - j % 2) / 2
  ∃ C D : Std.Usize, C.val = 2 * 2^a - 1 - r ∧ D.val = 2^a + r ∧
    ∃ c s, signing.fixed.sine C = ok c ∧ signing.fixed.sine D = ok s ∧
    (if j % 2 = 0 then ((c.val : ℤ), (s.val : ℤ)) else (-(s.val : ℤ), (c.val : ℤ))) =
      (nearest (Real.cos (paperAngle a j)), nearest (Real.sin (paperAngle a j)))

/-- The read at the current slot makes exactly the geometric axis choice.
The selected slot (possibly its partner) supplies the nearest slope. -/
def SigningSlope (a j : ℕ) : Prop :=
  let i := 2^a+j
  let t := paperAngle a j
  ∃ B : Std.Usize, B.val = i ∧ ∃ b, signing.fixed.slope_word B = ok b ∧
    (b.val < -2^64 ∨ 2^64 < b.val ↔ |Real.cos t| < |Real.sin t|) ∧
    ∃ J : Std.Usize, J.val = (if |Real.cos t| < |Real.sin t| then i ^^^ 1 else i) ∧
      ∃ s, signing.fixed.slope_word J = ok s ∧
      (if |Real.cos t| < |Real.sin t| then s.val else -s.val) =
        nearest ((coordinates a j).2 / (coordinates a j).1)

theorem signing_rotation {a j : ℕ} (ha : a ≤ 8) (hj : j < 2^a)
    (h : At codeTables.twiddle Tree.projectionTable codeTables.phase directCodeTables a j) :
    SigningRotation a j := by
  let r := (j - j % 2) / 2
  have hk : 2^a ≤ 2^8 := Nat.pow_le_pow_right (by norm_num) ha
  have hc : 2 * 2^a - 1 - r < 512 := by omega
  have hd : 2^a + r < 512 := by unfold r; omega
  obtain ⟨C,hC⟩ := index_word _ hc
  obtain ⟨D,hD⟩ := index_word _ hd
  obtain ⟨c,hc₁,hc₂⟩ := FixedLimb.fixed_sine_spec C (by omega)
  obtain ⟨s,hs₁,hs₂⟩ := FixedLimb.fixed_sine_spec D (by omega)
  refine ⟨C,D,hC,hD,c,s,hc₁,hs₁,?_⟩
  rw [hc₂,hs₂,hC,hD]
  exact h.rotation_words

theorem signing_slope {a j : ℕ} (ha : a ≤ 8) (hj : j < 2^a)
    (h : At codeTables.twiddle Tree.projectionTable codeTables.phase directCodeTables a j) :
    SigningSlope a j := by
  have hi := (slot ha hj).2.1
  have hs : Spec.Walk.swapped directCodeTables (2^a+j) ↔
      |Real.cos (paperAngle a j)| < |Real.sin (paperAngle a j)| := by
    rw [← h.angle]
    exact h.row.selects
  let k := if |Real.cos (paperAngle a j)| < |Real.sin (paperAngle a j)|
    then (2^a+j) ^^^ 1 else 2^a+j
  have hk : k < 512 := by
    unfold k
    split
    · exact Nat.xor_lt_two_pow (n := 9) hi (by decide)
    · exact hi
  obtain ⟨B,hB⟩ := index_word _ hi
  obtain ⟨J,hJ⟩ := index_word _ hk
  obtain ⟨b,hb₁,hb₂⟩ := FixedLimb.fixed_slope_word_spec B (by omega)
  obtain ⟨s,hs₁,hs₂⟩ := FixedLimb.fixed_slope_word_spec J (by omega)
  refine ⟨B,hB,b,hb₁,?_,J,hJ,s,hs₁,?_⟩
  · rw [hb₂, hB]
    exact hs
  · rw [hs₂, hJ, ← h.sign]
    unfold k
    by_cases hd : Spec.Walk.swapped directCodeTables (2^a+j)
    · simp only [hd, hs.mp hd, ↓reduceIte]
      rfl
    · simp only [hd, mt hs.mpr hd, ↓reduceIte]
      rfl

/-- The enclosure endpoints round to the actual signed TWIDDLE64 and
PHASE entries. The split and merge read the same pair from SIN. -/
structure RotationAt (a j : ℕ) : Prop where
  spec : At codeTables.twiddle Tree.projectionTable codeTables.phase directCodeTables a j
  sine_reads : SigningRotation a j
  slope_reads : SigningSlope a j
  sign : rotationAt (2^a+j) = rotation directCodeTables.sine (2^a) j
  cosine : Interval 62 (codeTables.twiddle (2^a+j) 0)
    (Real.cos (paperAngle a j)) (rotationAt (2^a+j)).1
  sine : Interval 62 (codeTables.twiddle (2^a+j) 1)
    (Real.sin (paperAngle a j)) (rotationAt (2^a+j)).2
  phase : Interval 32 (Tree.projectionTable (2^a+j))
    (project a j) (phaseAt (2^a+j))

theorem code_rotation_at {a j : ℕ} (ha : a ≤ 8) (hj : j < 2^a) : RotationAt a j := by
  have h := code_certified_projection.2.all_angles a ha j hj
  have hi := (slot ha hj).2.1
  have hc : (rotationAt (2^a+j)).1 = Spec.Spectrum.tw64 codeTables.twiddle (2^a+j) 0 :=
    Spectrum.tbl64_get _ _ hi (by decide)
  have hs : (rotationAt (2^a+j)).2 = Spec.Spectrum.tw64 codeTables.twiddle (2^a+j) 1 :=
    Spectrum.tbl64_get _ _ hi (by decide)
  have hp : phaseAt (2^a+j) = codeTables.phase (2^a+j) := Tree.phaseArr_get _ hi
  have h₁ : (coordinates a j).1 = Cert.Projection.phaseX directCodeTables.slope (2^a+j) :=
    (congrArg Prod.fst h.axes).symm
  have h₂ : (coordinates a j).2 = Cert.Projection.phaseY directCodeTables.slope (2^a+j) :=
    (congrArg Prod.snd h.axes).symm
  have he : project a j = Cert.Projection.kappaHat directCodeTables.slope (2^a+j) := by
    unfold project Math.FullProjection.slope round64
    rw [h₁, h₂, h.row.slope.word]
    rfl
  refine ⟨h, signing_rotation ha hj h, signing_slope ha hj h, ?_, ?_, ?_, ?_⟩
  · rw [h.rotation_words, ← h.angle, h.row.cosine.value.word, h.row.sine.value.word]
    exact Prod.ext hc hs
  · rw [hc, ← h.angle]
    exact h.row.cosine
  · rw [hs, ← h.angle]
    exact h.row.sine
  · rw [hp, he]
    exact h.row.projection

/-- Entry point for auditing Appendix B.3. The translated preparation
constants evaluate successfully, and both signing accessors return the
specified words at every in-range index. -/
structure PublicTables : Prop where
  original : Math.FullExpansion.CertifiedTables codeTables Tree.projectionTable directCodeTables
  projection : Certificate codeTables.twiddle Tree.projectionTable codeTables.phase directCodeTables
  twiddles : preparation.strict_spectrum.TWIDDLE64 = ok Spectrum.tbl64
  phases : preparation.strict_tree.PHASE = ok Tree.phaseArr
  sine : ∀ i : Std.Usize, i.val < 512 →
    ∃ r, signing.fixed.sine i = ok r ∧ r.val = directCodeTables.sine i.val
  slope : ∀ i : Std.Usize, i.val < 512 →
    ∃ r, signing.fixed.slope_word i = ok r ∧ r.val = directCodeTables.slope i.val
  angles : ∀ a, a ≤ 8 → ∀ j, j < 2^a → RotationAt a j

theorem appendix_b3 : PublicTables :=
  ⟨code_certified_projection.1, code_certified_projection.2, Spectrum.TWIDDLE64_eq,
    Tree.PHASE_eq, FixedLimb.fixed_sine_spec, FixedLimb.fixed_slope_word_spec,
    fun _ ha _ hj => code_rotation_at ha hj⟩

end FalconQ64.Refine.FullExpansion
