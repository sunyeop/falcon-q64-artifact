/-
Machine data used in the D.7 word estimates. Rotation bounds come
directly from the D.4 certificates. Only local word lemmas are reused
from WordRange. The node-majorant input and output chains are absent.
-/
import FalconQ64.Math.FullExpansionLevelSupport
import FalconQ64.Math.WordRange

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Level

open FalconQ64.Spec.Walk
open FalconQ64.Spec.Storage (ExpandedKey)
open FalconQ64.Spec.KeyDomain (Poly KeyCond)
open FalconQ64.Math.WalkError
open FalconQ64.Cert.Online (tauR RotationClose uR)
open FalconQ64.Math.WordRange (sine_word_le setup_slope setup_node kappa_one_le raw_of_norm)

noncomputable section

variable {S : Tables} {t : ExpandedKey} {n k d p : ℕ} {f g F G : Poly n}
  {b : Bool} {res : ℕ → ℤ} {z : History} {x : WalkPoly ℤ}

/-- The Q16.64 encoding alone bounds each sign-extended component,
including the negative endpoint of the signed interval. -/
theorem root_q16 (ht : Spec.Storage.InRange t) (i : ℕ) :
    |(rootWord t i : ℝ)| ≤ 2 ^ 15 * 2 ^ 64 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hroots, -, -, -, -⟩ := ht
  have h : |rootWord t i| ≤ (2 : ℤ) ^ 15 * 2 ^ 64 := by
    unfold rootWord
    rcases Math.Walk.mw_getD_mem_or t.roots i 0 with hm | he
    · have hv := hroots _ hm
      unfold Spec.Storage.rootLimit Spec.Storage.rootCellBytes at hv
      rw [abs_le]
      norm_num at hv ⊢
      omega
    · rw [he]
      norm_num
  exact_mod_cast h

structure Machine (S : Tables) (t : ExpandedKey) (f g F G : Poly n) : Prop where
  ctx : Context S t f g F G
  storage : Spec.Storage.InRange t
  logn : 1 ≤ t.logn
  words : ∀ i, Spec.Fixed.InWord (S.slope i)
  slope : ∀ j, 1 ≤ j → j < 512 → |S.slope (if swapped S j then j ^^^ 1 else j)| ≤ 2 ^ 64
  node : ∀ d p i, |nodeWord t d p i| ≤ 2 ^ 64
  root : ∀ i, |(rootWord t i : ℝ)| ≤ 2 ^ 15 * 2 ^ 64

theorem admission_machine {xof : Spec.Expand.Xof} {tabs : Spec.Expand.Tables} {P : ℕ → ℤ}
    {q : ℕ → ℝ} {raw : List ℕ} (ha : Admission xof tabs q raw f g F G t)
    (hx : Theorem1.SeedBytes xof) (hc : CertifiedTables tabs P S)
    (he : Spec.KeyDomain.Encoded n raw f g F) (hu : UnitModQ f)
    (hk : KeyCond n f g F G) : Machine S t f g F G := by
  obtain ⟨_,hs⟩ := auxiliary_setup hx hc he hu hk ha.prepared
  refine ⟨admission_context ha hx hc he hu hk, ha.guarantee.in_range, ?_, hc.slope_words,
    setup_slope hs, setup_node hs, root_q16 ha.guarantee.in_range⟩
  rw [ha.guarantee.logn_eq]
  rcases hk.deg with e | e <;> rw [e] <;> decide +kernel

theorem Context.sine (h : Context S t f g F G) (hd : k+1+d = leafLevel n) :
    ∀ q ∈ Cert.Online.rotPairs (k+2),
      |(S.sine q.1 : ℤ)| ≤ 2 ^ 64 ∧ |(S.sine q.2 : ℤ)| ≤ 2 ^ 64 := by
  intro q hq
  have hk := h.level hd
  have he := (h.rotation _ (by omega) hk q hq).trans (Cert.Online.omegaList_le_tau _ (by omega) hk)
  exact ⟨sine_word_le _ _ ((pair_left _ _ (abs_nonneg _)).trans he),
    sine_word_le _ _ ((pair_right _ _ (abs_nonneg _)).trans he)⟩

theorem Context.kappa (h : Context S t f g F G) : 1 ≤ kappaM n ∧ kappaM n ≤ 23 := by
  constructor
  · rw [h.cert.factors.size]
    exact kappa_one_le _
  · rw [kappaM, Real.sqrt_le_left (by norm_num)]
    have hn : (n : ℝ) ≤ 1024 := by exact_mod_cast (show n ≤ 1024 by have := h.cert.key.deg; omega)
    linarith

theorem below_width (h : Context S t f g F G) (hd : k+d = leafLevel n) :
    width k ≤ n := (size_at h.cert hd).symm.trans_le (Nat.div_le_self ..)

theorem kappa_le {m : ℕ} (hm : m ≤ n) : kappaM m ≤ kappaM n := by
  apply Real.sqrt_le_sqrt
  exact div_le_div_of_nonneg_right (by exact_mod_cast hm) (by norm_num)

/-- Integer floor avoids a four-word rounding surcharge when a bound
is used four times in the same merge or split. -/
def rawLimit (m : ℕ) (B : ℝ) : ℤ := ⌊kappaM m * B * 2^64⌋

theorem rawLimit_le (m : ℕ) (B : ℝ) : (rawLimit m B : ℝ) ≤ kappaM m * B * 2^64 :=
  Int.floor_le _

theorem raw_le {m : ℕ} {B : ℝ} (h : wnorm m x ≤ B) (i : ℕ) (hi : i < m) :
    |x i| ≤ rawLimit m B :=
  Int.le_floor.mpr (by simpa only [Int.cast_abs] using raw_of_norm m (by omega) x B h i hi)

def rawMax (n : ℕ) := 4 * kappaM n * 2^20 * 2^64 + 1

theorem Context.rawMax_lt (h : Context S t f g F G) : rawMax n < 2^27 * 2^64 := by
  unfold rawMax
  linarith only [h.kappa.2]

theorem Context.rawMax_real (h : Context S t f g F G) :
    4 * kappaM n * 2^20 + uR < 2^27 := by
  unfold uR
  linarith only [h.kappa.2]

theorem Safe.input (ha : Safe k (profile S t n b res z k d p x)) :
    wnorm (width k) x < 2^20 := by
  have hh := ha.T _ le_rfl
  rw [profile_top] at hh
  exact hh

theorem Safe.output (ha : Safe k (profile S t n b res z k d p x)) :
    wnorm (width k) (walkTree (fxArith S t) n b res z k d p x).ret < 2^16 := by
  have hh := ha.U _ le_rfl
  rw [profile_top] at hh
  exact hh

theorem Safe.children {r s : Profile} {a : Norms}
    (hb : Safe (k+1) (branch k a r s)) (hr : Law n k 1 r) (hs : Law n k 1 s) :
    Safe k r ∧ Safe k s := by
  have hu (i : ℕ) (hi : i ≤ k) : pair (r i).U (s i).U < 2^16 := by
    have h := hb.U i (by omega)
    rw [branch_child hi] at h
    exact h
  have ht (i : ℕ) (hi : i ≤ k) : pair (r i).T (s i).T < 2^20 := by
    have h := hb.T i (by omega)
    rw [branch_child hi] at h
    exact h
  exact ⟨⟨fun i hi => (pair_left _ _ (hr.pos i hi).U).trans_lt (hu i hi),
           fun i hi => (pair_left _ _ (hr.pos i hi).T).trans_lt (ht i hi)⟩,
         ⟨fun i hi => (pair_right _ _ (hs.pos i hi).U).trans_lt (hu i hi),
           fun i hi => (pair_right _ _ (hs.pos i hi).T).trans_lt (ht i hi)⟩⟩

end

end FalconQ64.Math.FullExpansion.Level
