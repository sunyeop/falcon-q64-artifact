/-
Complete D.7 for arbitrary histories with the stated support.
The product-of-sums bound uses the complex product at each frequency,
not separate worst-case bounds on both multiplicands.
-/
import FalconQ64.Math.FullExpansionLevelExactRoot

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Level

open FalconQ64.Spec.Walk
open FalconQ64.Spec.Storage (ExpandedKey)
open FalconQ64.Spec.KeyDomain (Poly KeyCond)
open FalconQ64.Math.WalkError
open FalconQ64.Cert.Online (tauR RotationClose uR)
open FalconQ64.Math.FullExpansion.Factor (fixedWalk)
open FalconQ64.Math.WordRange (root_slot_tight raw_of_norm)

noncomputable section

variable {S : Tables} {t : ExpandedKey} {n k d p : ℕ} {f g F G : Poly n}
  {b : Bool} {res : ℕ → ℤ} {z : History} {x : WalkPoly ℤ}

theorem Context.root_tight (h : Context S t f g F G) {v : ℤ}
    (hv : (|v| : ℝ) * 2^64 ≤ 2 * Real.sqrt 2 * rootLimit n + 2^65) :
    RawSafe n v := by
  have hp : 0 ≤ rootLimit n := by unfold rootLimit kappaM; positivity
  have hs : 2*Real.sqrt 2 ≤ 3 := by
    have ht : Real.sqrt 2 ≤ 3/2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  have ht := mul_le_mul_of_nonneg_right hs hp
  apply le_of_mul_le_mul_right _ (by norm_num : (0:ℝ) < 2^64)
  unfold rootLimit at ht hv
  unfold rawMax
  linarith only [h.kappa.1,ht,hv]

theorem Context.root_sum (h : Context S t f g F G) {a b : ℤ}
    (ha : |(a:ℝ)| ≤ kappaM n * 2^16 * 2^64)
    (hb : |(b:ℝ)| ≤ kappaM n * 2^16 * 2^64) : RawSafe n (a+b) := by
  unfold RawSafe rawMax
  push_cast
  linarith only [abs_add_le (a:ℝ) b,ha,hb,h.kappa.1]

theorem Machine.root_temps (h : Machine S t f g F G) (hx : wnorm n x < 2^16)
    (hs : wnormR n (storedRoot t (toR x)) < 2^20) : RawList n (fxRootMulT t x) := by
  intro v hv
  have ht := h.ctx.cert.factors.degree
  simp only [fxRootMulT,List.mem_flatMap,List.mem_range] at hv
  obtain ⟨i,hi,hv⟩ := hv
  rw [ht] at hi
  unfold fxRootSlot at hv
  simp only [ht, List.mem_cons,List.not_mem_nil,or_false] at hv
  have hp := h.ctx.root_component hs i hi
  have hp₀ : 0 ≤ rootLimit n := by unfold rootLimit kappaM; positivity
  have hmul := root_slot_tight (x i) (x (n/2+i)) (rootWord t i) (rootWord t (n/2+i))
    (rootLimit n) hp₀ hp.1 hp.2
  have hw (j : ℕ) (hj : j < n) : |(x j : ℝ)| ≤ kappaM n * 2^16 * 2^64 := by
    exact raw_of_norm n (by omega) x _ hx.le j hj
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h.ctx.root_tight (hmul _ (by simp))
  · exact h.ctx.root_tight (hmul _ (by simp))
  · exact h.ctx.root_sum (hw _ (by omega)) (hw _ (by omega))
  · have hm : (2:ℝ)^15 * 2^64 ≤ kappaM n * 2^16 * 2^64 := by linarith only [h.ctx.kappa.1]
    exact h.ctx.root_sum ((h.root _).trans hm) ((h.root _).trans hm)
  · exact h.ctx.root_tight (hmul _ (by simp))
  · exact h.ctx.root_tight (hmul _ (by simp))
  · exact h.ctx.root_tight (hmul _ (by simp))

def Centered (tg : Target) := ∀ j, |tg.a0 j| ≤ 6144 ∧ |tg.a1 j| ≤ 6144

variable {tg : Target}

theorem Machine.temporaries (h : Machine S t f g F G)
    (ht : Centered tg) (hz : InSupport S t tg z) :
    RawList n ((fixedWalk S t n tg z).temps (fxArith S t)) := by
  obtain ⟨hr,hl⟩ := h.ctx.range hz
  have hx : wnorm n (fixedWalk S t n tg z).right.ret < 2^16 := by
    have he := hr.output
    rw [show width (leafLevel n) = n from h.ctx.cert.factors.size.symm] at he
    exact he
  have hR := h.subtree (by omega) (by decide +kernel) (fun j => (ht j).2) hr
  have hL := h.subtree (by omega) (by decide +kernel) (fun j => (ht j).1) hl
  exact (hR.append (h.root_temps hx (h.ctx.root_cap hz))).append hL

theorem Machine.raw_intermediate (h : Machine S t f g F G)
    (ht : Centered tg) (hz : InSupport S t tg z)
    (v : ℤ) (hv : v ∈ (fixedWalk S t n tg z).temps (fxArith S t)) :
    |(v:ℝ)| / 2^64 ≤ 4*kappaM n*2^20 + uR ∧ 4*kappaM n*2^20 + uR < 2^27 := by
  refine ⟨?_,h.ctx.rawMax_real⟩
  rw [div_le_iff₀ (by positivity)]
  refine (h.temporaries ht hz v hv).trans_eq ?_
  unfold rawMax uR
  ring

theorem Machine.words_safe (h : Machine S t f g F G)
    (ht : Centered tg) (hz : InSupport S t tg z)
    (v : ℤ) (hv : v ∈ (fixedWalk S t n tg z).temps (fxArith S t)) :
    |v| < 2^91 ∧ Spec.Fixed.InWord v := by
  have he : (|v| : ℝ) < 2^91 := (h.temporaries ht hz v hv).trans_lt
    (h.ctx.rawMax_lt.trans_eq (by norm_num))
  have h' : |v| < 2^91 := by exact_mod_cast he
  exact ⟨h', by unfold Spec.Fixed.InWord; rw [abs_lt] at h'; omega⟩

end

end FalconQ64.Math.FullExpansion.Level
