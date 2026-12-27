/-
Conditioning on the observable output history of the 640-byte block.
Both the unused 80-bit pair and the next output are covered, including
the odd positions where the first member of the pair has been revealed.
-/
import FalconQ64.Math.IndependentBlockDist

set_option autoImplicit false

namespace FalconQ64.Math.IndependentBlockDist

open FalconQ64.Spec FalconQ64.Spec.IndependentGroup FalconQ64.Spec.PathDist
open FalconQ64.Spec.DirectGroup (Policy drawParams uniformPMF)
open FalconQ64.Math.DirectBlockDist (uniformPMF_apply uniformPMF_resample)
open scoped ENNReal

def history (deg : Degree) (π : Policy) (n : ℕ) (b : Block640) : List ℤ :=
  (runBlock deg π b).take n

theorem run_length (deg : Degree) (π : Policy) (n : ℕ) (pre : List ℤ) (j : ℕ) (d : Inputs64) :
    (run deg π n pre j d).length = n := by
  induction n generalizing pre j with
  | zero => rfl
  | succ n ih => simp only [run, List.length_cons, ih]

theorem history_eq (deg : Degree) (π : Policy) (n : ℕ) (hn : n ≤ 64) (b : Block640) :
    history deg π n b = run deg π n [] 0 (decodeBlock b) := by
  have he := run_add deg π n (64 - n) [] 0 (decodeBlock b)
  rw [show n + (64 - n) = 64 by omega] at he
  rw [history, runBlock_eq, he]
  exact List.take_left' (run_length _ _ _ _ _ _)

/-- Future inputs need not be fixed to determine an observed prefix. -/
theorem future_update (deg : Degree) (π : Policy) (n : ℕ) (pre : List ℤ) (j : ℕ)
    (d : Inputs64) (i : Fin 64) (x : Input80) (hi : j + n ≤ i.val) :
    run deg π n pre j (Function.update d i x) = run deg π n pre j d := by
  induction n generalizing pre j with
  | zero => rfl
  | succ n ih =>
    have hj : j < 64 := by omega
    have hji : (⟨j, hj⟩ : Fin 64) ≠ i := by
      intro he
      have : j = i.val := congrArg Fin.val he
      omega
    have ha : inputAt (Function.update d i x) j = inputAt d j := by
      simp only [inputAt, dite_eq_left hj, Function.update_of_ne hji]
    simp only [run, ha]
    rw [ih _ _ (by omega)]

private theorem fresh_of_update {α β γ : Type} [Fintype α] [Nonempty α] [Fintype γ] [Nonempty γ]
    (replace : α → γ → α) (read : α → γ) (observe : α → β)
    (restore : ∀ d x, replace (replace d x) (read d) = d)
    (read_back : ∀ d x, read (replace d x) = x)
    (invariant : ∀ d x, observe (replace d x) = observe d) :
    (uniformPMF α).map (fun d => (observe d, read d)) =
      ((uniformPMF α).map observe).bind (fun pre => (uniformPMF γ).map (Prod.mk pre)) := by
  conv_lhs => rw [← uniformPMF_resample replace read restore read_back]
  rw [PMF.map_bind, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun d => ?_)
  rw [PMF.map_comp]
  simp only [Function.comp_def, invariant, read_back]

/-- The next raw 80 bits are independent of the entire observable history. -/
theorem history_fresh (deg : Degree) (π : Policy) (i : Fin 64) :
    uniformBlock.map (fun b => (history deg π i.val b, decodeBlock b i)) =
      (uniformBlock.map (history deg π i.val)).bind
        (fun pre => (uniformPMF Input80).map (Prod.mk pre)) := by
  let observe := run deg π i.val [] 0
  have he : history deg π i.val = observe ∘ decodeBlock :=
    funext (history_eq deg π _ i.isLt.le)
  rw [he]
  change uniformBlock.map ((fun d => (observe d, d i)) ∘ decodeBlock) = _
  rw [← PMF.map_comp, ← PMF.map_comp, decode_uniform]
  exact fresh_of_update (fun d x => Function.update d i x) (fun d => d i) observe
    (by intro d x; simp) (by intro d x; simp)
    (fun d x => future_update deg π _ _ _ d i x (by omega))

private theorem product_mass {α β : Type} (p : PMF α) (q : PMF β) (a : α) (b : β) :
    dens (p.bind fun x => q.map (Prod.mk x)) (a, b) = dens p a * dens q b := by
  classical
  rw [dens, PMF.bind_apply, tsum_eq_single a]
  · rw [PMF.map_apply, tsum_eq_single b]
    · simp only [ite_true, ENNReal.toReal_mul, dens]
    · intro y hy
      simp [Ne.symm hy]
  · intro x hx
    simp [PMF.map_apply, Ne.symm hx]

theorem fresh_given_history (deg : Degree) (π : Policy) (i : Fin 64)
    (zs : List ℤ) (hz : dens (uniformBlock.map (history deg π i.val)) zs ≠ 0) (x : Input80) :
    dens (uniformBlock.map (fun b => (history deg π i.val b, decodeBlock b i))) (zs, x) /
      dens (uniformBlock.map (history deg π i.val)) zs = 1 / 2 ^ 80 := by
  have hu : dens (uniformPMF Input80) x = 1 / 2 ^ 80 := by
    rw [dens, uniformPMF_apply, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    norm_num
  rw [history_fresh, product_mass, hu, div_eq_iff hz, mul_comm]

theorem history_dist (deg : Degree) (π : Policy) (n : ℕ) (hn : n ≤ 64) :
    uniformBlock.map (history deg π n) = seqDist (blockKernel deg π) n [] := by
  have he : history deg π n = run deg π n [] 0 ∘ decodeBlock :=
    funext (history_eq deg π n hn)
  rw [he, ← PMF.map_comp, decode_uniform, run_dist deg π n [] 0 (by omega)]

private theorem seqDens_snoc {α : Type} (k : List α → α → ℝ) (n : ℕ)
    (pre zs : List α) (z : α) :
    seqDens k (n + 1) pre (zs ++ [z]) = seqDens k n pre zs * k (pre ++ zs) z := by
  induction n generalizing pre zs with
  | zero =>
    cases zs with
    | nil => simp [seqDens]
    | cons x xs => cases xs <;> simp [seqDens]
  | succ n ih =>
    cases zs with
    | nil => simp [seqDens]
    | cons x xs =>
      rw [List.cons_append, seqDens_succ_cons, seqDens_succ_cons, ih]
      simp only [List.append_assoc, List.cons_append, List.nil_append, mul_assoc]

/-- The observed prefix masses factor even for histories of probability zero. -/
theorem history_extend (deg : Degree) (π : Policy) (n : ℕ) (hn : n < 64)
    (zs : List ℤ) (z : ℤ) :
    dens (uniformBlock.map (history deg π (n + 1))) (zs ++ [z]) =
      dens (uniformBlock.map (history deg π n)) zs * dens (K deg (drawParams π zs)) z := by
  rw [history_dist _ _ _ hn, history_dist _ _ _ hn.le, seqDist_toReal, seqDist_toReal,
    seqDens_snoc, List.nil_append]
  rfl

/-- After any positive-probability history, the actual next-output law is K. -/
theorem output_given_history (deg : Degree) (π : Policy) (n : ℕ) (hn : n < 64)
    (zs : List ℤ) (hz : dens (uniformBlock.map (history deg π n)) zs ≠ 0) (z : ℤ) :
    dens (uniformBlock.map (history deg π (n + 1))) (zs ++ [z]) /
      dens (uniformBlock.map (history deg π n)) zs = dens (K deg (drawParams π zs)) z := by
  rw [history_extend deg π n hn, div_eq_iff hz, mul_comm]

end FalconQ64.Math.IndependentBlockDist
