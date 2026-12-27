/-
Integer bounds for all terms before the root merge. A split uses
4 kappa_m 2^20. Correction, reversal and merge use at most
kappa_(m/2) (4 * 2^16 + 2 tau), in real units.
-/
import FalconQ64.Math.FullExpansionLevelRaw

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Level

open FalconQ64.Spec.Walk
open FalconQ64.Spec.Storage (ExpandedKey)
open FalconQ64.Spec.KeyDomain (Poly KeyCond)
open FalconQ64.Math.WalkError
open FalconQ64.Cert.Online (tauR RotationClose uR)
open FalconQ64.Math.WordRange (tauR_bounds abs_add_le' abs_sub_le' leaf_center_le
  split_temps_le merge_temps_le correct_temps_le)

noncomputable section

variable {S : Tables} {t : ExpandedKey} {n k d p : ℕ} {f g F G : Poly n}
  {b : Bool} {res : ℕ → ℤ} {z : History} {x : WalkPoly ℤ}

def RawSafe (n : ℕ) (v : ℤ) := (|v| : ℝ) ≤ rawMax n
def RawList (n : ℕ) (l : List ℤ) := ∀ v ∈ l, RawSafe n v

def outputLimit (m : ℕ) := rawLimit m (2^16)
def correctionLimit (m : ℕ) := rawLimit m (2^16 + 2*tauR)
def mergeLimit (m : ℕ) := outputLimit m + correctionLimit m + 2 * outputLimit m

theorem rawLimit_nonneg (m : ℕ) {B : ℝ} (hb : 0 ≤ B) : 0 ≤ rawLimit m B := by
  apply Int.floor_nonneg.mpr
  unfold kappaM
  positivity

theorem merge_limit (m : ℕ) :
    (mergeLimit m : ℝ) ≤ kappaM m * (4 * 2^16 + 2*tauR) * 2^64 := by
  unfold mergeLimit outputLimit correctionLimit
  push_cast
  linarith only [rawLimit_le m (2^16), rawLimit_le m (2^16 + 2*tauR)]

theorem merge_small {m : ℕ} {v : ℤ} (hm : m ≤ n) (hv : |v| ≤ mergeLimit m) : RawSafe n v := by
  have hκ := kappa_le hm
  have hb : 4 * (2:ℝ)^16 + 2*tauR ≤ 4*2^20 := by linarith only [tauR_bounds.2]
  have hr := mul_le_mul hκ hb
    (by have := tauR_nonneg; positivity) (Real.sqrt_nonneg _)
  have hh : (|v| : ℝ) ≤ mergeLimit m := by exact_mod_cast hv
  refine hh.trans ((merge_limit m).trans ?_)
  unfold rawMax
  linarith only [hr]

theorem input_small {m : ℕ} {v : ℤ} (hm : m ≤ n) (hv : |v| ≤ 4 * rawLimit m (2^20)) :
    RawSafe n v := by
  have hh : (|v| : ℝ) ≤ 4 * rawLimit m (2^20) := by exact_mod_cast hv
  unfold RawSafe rawMax
  linarith only [kappa_le hm, hh, rawLimit_le m (2^20)]

theorem raw_input {m : ℕ} (hm : m ≤ n) (hx : wnorm m x ≤ 2^20)
    (i : ℕ) (hi : i < m) : RawSafe n (x i) := by
  have h := raw_le hx i hi
  exact input_small hm (by have := abs_nonneg (x i); omega)

theorem raw_output {m : ℕ} (hm : m ≤ n) (hx : wnorm m x ≤ 2^16)
    (i : ℕ) (hi : i < m) : RawSafe n (x i) :=
  raw_input hm (hx.trans (by norm_num)) i hi

theorem undo_bound {m : ℕ} {a c : WalkPoly ℤ} (b : Bool)
    (ha : ∀ i < m, |a i| ≤ outputLimit m) (hc : ∀ i < m, |c i| ≤ correctionLimit m)
    (i : ℕ) (hi : i < m) : |undo b a c i| ≤ outputLimit m + correctionLimit m := by
  cases b
  · exact abs_sub_le' (ha i hi) (hc i hi)
  · exact abs_add_le' (ha i hi) (hc i hi)

theorem Machine.split (h : Machine S t f g F G) (hd : k+1+d = leafLevel n)
    (hx : wnorm (width (k+1)) x ≤ 2^20) : RawList n (fxSplitT S (width (k+1)) x) :=
  fun v hv => input_small (below_width h.ctx hd)
    (split_temps_le S (k+2) (by omega) x _ (raw_le hx) (h.ctx.sine hd) v hv)

theorem Machine.correct (h : Machine S t f g F G) (hd : k+1+d = leafLevel n)
    (p : ℕ) (hx : wnorm (width k) x ≤ 2^16) :
    RawList n (fxCorrectT S t (width (k+1)) d p x) := by
  have hm := below_width h.ctx (show k+(d+1) = leafLevel n by omega)
  have hhalf : 2^(k+2) / 2 = width k := half_width k
  have hb : 4 ≤ 2^(k+2) := width_ge_four k
  have hs : width k ≤ 512 := by
    have hit : 2^(k+2) ≤ n := below_width h.ctx hd
    have := h.ctx.cert.key.deg
    omega
  have hv := correct_temps_le S t (k+2) d p (by omega) x (outputLimit (width k))
    (fun i hi => raw_le hx i (by omega))
    (fun j hj hj' => h.slope j (by omega) (by omega)) (h.node d p)
  intro v hmem
  have hlo : 0 ≤ outputLimit (width k) := rawLimit_nonneg _ (by norm_num)
  have hlc : 0 ≤ correctionLimit (width k) := rawLimit_nonneg _ (by have := tauR_nonneg; positivity)
  apply merge_small hm
  unfold mergeLimit
  have := hv v hmem
  omega

theorem Machine.merge (h : Machine S t f g F G) (hd : k+1+d = leafLevel n)
    {a r : WalkPoly ℤ} (ha : ∀ i < width k, |a i| ≤ outputLimit (width k) + correctionLimit (width k))
    (hr : wnorm (width k) r ≤ 2^16) :
    RawList n (fxMergeT S (width (k+1)) a r) := by
  have hm := below_width h.ctx (show k+(d+1) = leafLevel n by omega)
  have hhalf : 2^(k+2) / 2 = width k := half_width k
  intro v hv
  apply merge_small hm
  exact merge_temps_le S (k+2) (by omega) a r _ _ (fun i hi => ha i (by omega))
    (fun i hi => raw_le hr i (by omega)) (h.ctx.sine hd) v hv

end

end FalconQ64.Math.FullExpansion.Level
