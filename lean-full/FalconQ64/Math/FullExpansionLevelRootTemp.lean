/-
The first subtraction in signing/fixed.rs mul_root is separately
packed by Rust. The algebraic model only records the result after
both subtractions. Here the first result also satisfies D.7.
-/
import FalconQ64.Math.FullExpansionLevelDrive

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Level

open FalconQ64.Spec.Walk
open FalconQ64.Spec.Storage (ExpandedKey)
open FalconQ64.Spec.KeyDomain (Poly KeyCond)
open FalconQ64.Math.WalkError
open FalconQ64.Cert.Online (tauR RotationClose uR)
open FalconQ64.Math.FullExpansion.Factor (fixedWalk)
open FalconQ64.Math.Walk (word_of_inWord fixed_mul_eq pk_eq rootWord_inWord)
open FalconQ64.Spec.Fixed (InWord)

noncomputable section

variable {S : Tables} {t : ExpandedKey} {n k d p : ℕ} {f g F G : Poly n}
  {b : Bool} {res : ℕ → ℤ} {z : History} {x : WalkPoly ℤ}

def intermediate (a b c d : ℤ) := rmul (a+b) (c+d) - rmul a c

def packedIntermediate (a b c d : ℤ) :=
  Spec.Fixed.sub
    (Spec.Fixed.pk (Spec.Fixed.mul (Spec.Fixed.add a b) (Spec.Fixed.add c d)))
    (Spec.Fixed.pk (Spec.Fixed.mul a c))

/-- Before rounding, (a+b)(c+d)-ac is the imaginary component
plus bd. The two rounded real products cost just one Q64 unit. -/
theorem intermediate_error (a b c d : ℤ) :
    |(intermediate a b c d : ℝ) * 2^64 - ((a:ℝ)*d + b*c + b*d)| ≤ 2^64 := by
  obtain ⟨e,he,hr⟩ := rmul_real' a c
  obtain ⟨e',he',hr'⟩ := rmul_real' (a+b) (c+d)
  have hm : (intermediate a b c d : ℝ) * 2^64 - ((a:ℝ)*d + b*c + b*d) =
      (e'-e) * 2^64 := by
    unfold intermediate
    rw [Int.cast_sub,hr',hr]
    push_cast
    ring
  have hd : |e'-e| ≤ 1 := by rw [abs_le] at he he' ⊢; constructor <;> linarith
  rw [hm, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^64)]
  exact (mul_le_mul_of_nonneg_right hd (by positivity)).trans_eq (one_mul _)

/-- With each exact component bounded by Q, the product of the
two complex moduli is at most sqrt(2) Q. This also controls bd. -/
theorem intermediate_tight (a b c d : ℤ) (Q : ℝ) (hQ : 0 ≤ Q)
    (h1 : |(a:ℝ)*c - b*d| ≤ Q) (h2 : |(a:ℝ)*d + b*c| ≤ Q) :
    (|intermediate a b c d| : ℝ) * 2^64 ≤ (1 + Real.sqrt 2) * Q + 2^64 := by
  have he : ((a:ℝ)*c - b*d)^2 + ((a:ℝ)*d + b*c)^2 =
      ((a:ℝ)*c)^2 + ((a:ℝ)*d)^2 + ((b:ℝ)*c)^2 + ((b:ℝ)*d)^2 := by ring
  have hb : ((b:ℝ)*d)^2 ≤ 2 * Q^2 := by
    linarith only [he,sq_le_of_abs h1,sq_le_of_abs h2,sq_nonneg ((a:ℝ)*c),
      sq_nonneg ((a:ℝ)*d),sq_nonneg ((b:ℝ)*c)]
  have hb' : |(b:ℝ)*d| ≤ Real.sqrt 2 * Q := by
    rw [← Real.sqrt_sq (abs_nonneg _),sq_abs,show Real.sqrt 2 * Q = Real.sqrt (2 * Q^2) by
      rw [Real.sqrt_mul (by norm_num),Real.sqrt_sq hQ]]
    exact Real.sqrt_le_sqrt hb
  have hv := (abs_add_le ((a:ℝ)*d + b*c) ((b:ℝ)*d)).trans (add_le_add h2 hb')
  have hbnd := (abs_sub_abs_le_abs_sub ((intermediate a b c d : ℝ) * 2^64)
    ((a:ℝ)*d + b*c + b*d)).trans (intermediate_error a b c d)
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^64)] at hbnd
  linarith only [hbnd,hv]

/-- The same bound as for the other three-product temporaries, so
the packed subtraction follows the common D.7 range check. -/
theorem intermediate_bound (a b c d : ℤ) (Q : ℝ) (hQ : 0 ≤ Q)
    (h1 : |(a:ℝ)*c - b*d| ≤ Q) (h2 : |(a:ℝ)*d + b*c| ≤ Q) :
    (|intermediate a b c d| : ℝ) * 2^64 ≤ 2 * Real.sqrt 2 * Q + 2^65 := by
  refine (intermediate_tight a b c d Q hQ h1 h2).trans ?_
  have hq := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ Real.sqrt 2 by
    rw [Real.one_le_sqrt]; norm_num) hQ
  linarith only [hq]

theorem packedIntermediate_eq (a b c d : ℤ) (ha : InWord a) (hc : InWord c)
    (hab : InWord (a+b)) (hcd : InWord (c+d)) (hac : InWord (rmul a c))
    (htot : InWord (rmul (a+b) (c+d))) (h : InWord (intermediate a b c d)) :
    packedIntermediate a b c d = intermediate a b c d := by
  unfold packedIntermediate Spec.Fixed.sub Spec.Fixed.add
  rw [word_of_inWord _ hab,word_of_inWord _ hcd,fixed_mul_eq _ _ hab hcd,
    fixed_mul_eq _ _ ha hc,word_of_inWord _ htot,word_of_inWord _ hac,
    pk_eq _ htot,pk_eq _ hac]
  exact word_of_inWord _ h

def ExtraRoot (t : ExpandedKey) (n : ℕ) (x : WalkPoly ℤ) (i : ℕ) :=
  let a := x i
  let b := x (t.n/2+i)
  let c := rootWord t i
  let d := rootWord t (t.n/2+i)
  let v := intermediate a b c d
  |(v:ℝ)| / 2^64 ≤ 4*kappaM n*2^20 + uR ∧ 4*kappaM n*2^20 + uR < 2^27 ∧
    |v| < 2^91 ∧ InWord v ∧ packedIntermediate a b c d = v

theorem Context.raw_word (h : Context S t f g F G) {v : ℤ} (hv : RawSafe n v) :
    |v| < 2^91 ∧ InWord v := by
  have he : (|v| : ℝ) < 2^91 := hv.trans_lt (h.rawMax_lt.trans_eq (by norm_num))
  have hb : |v| < 2^91 := by exact_mod_cast he
  exact ⟨hb,by unfold InWord; rw [abs_lt] at hb; omega⟩

theorem Machine.extra (h : Machine S t f g F G) (hx : wnorm n x < 2^16)
    (hs : wnormR n (storedRoot t (toR x)) < 2^20) (i : ℕ) (hi : i < n/2) :
    ExtraRoot t n x i := by
  have hn := h.ctx.cert.factors.degree
  have hw (v : ℤ) (hv : v ∈ (fxRootSlot t x i).2) : InWord v :=
    (h.ctx.raw_word (h.root_temps hx hs v
      (Math.Walk.mw_memT (fxRootSlot t x) (t.n/2) i (by rwa [hn]) v hv))).2
  unfold fxRootSlot at hw
  unfold ExtraRoot
  dsimp only at hw ⊢
  rw [hn] at hw ⊢
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at hw
  have hb := h.ctx.root_component hs i hi
  have hv := h.ctx.root_tight (intermediate_bound _ _ _ _ (rootLimit n)
    (by unfold rootLimit kappaM; positivity) hb.1 hb.2)
  obtain ⟨hv₁,hv₂⟩ := h.ctx.raw_word hv
  refine ⟨?_,h.ctx.rawMax_real,hv₁,hv₂,packedIntermediate_eq _ _ _ _
    (h.ctx.raw_word (raw_output le_rfl hx.le _ (by omega))).2
    (rootWord_inWord t h.storage _) hw.2.2.1 hw.2.2.2.1 hw.1 hw.2.2.2.2.1 hv₂⟩
  rw [div_le_iff₀ (by positivity)]
  refine hv.trans_eq ?_
  unfold rawMax uR
  ring

theorem Machine.extra_supported (h : Machine S t f g F G) {tg : Target}
    (hz : InSupport S t tg z) (i : ℕ) (hi : i < n/2) :
    ExtraRoot t n (fixedWalk S t n tg z).right.ret i := by
  have he := (h.ctx.range hz).1.output
  rw [show width (leafLevel n) = n from h.ctx.cert.factors.size.symm] at he
  exact h.extra he (h.ctx.root_cap hz) i hi

theorem Machine.extra_drive {σ : Type} {draw : σ → ℕ → ℤ → Draw σ} {s s' : σ} {tg : Target}
    {out : WalkOut ℤ} {zs : List ℤ} (h : Machine S t f g F G)
    (ha : Agreement S t n tg draw s s' out zs) (i : ℕ) (hi : i < n/2) :
    ExtraRoot t n out.right.ret i := by
  rw [← ha.recurrence]
  exact h.extra_supported ha.support i hi


end

end FalconQ64.Math.FullExpansion.Level
