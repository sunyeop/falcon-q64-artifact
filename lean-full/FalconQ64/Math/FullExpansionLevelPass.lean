/-
Three passes of check_centers.subtree. H scales all constant terms.
H=1 evaluates the paper's formulas and H=0 isolates the linear part.
-/
import FalconQ64.Math.FullExpansionLevelUpper

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Level

open FalconQ64.Cert.Online (tauR)

noncomputable section

def outputs (k : ℕ) (H E : ℝ) : ℕ → ℝ
  | 0 => (1821/1000) * E
  | j+1 => nextU j (count k (j+1) * H) (outputs k H E j)

def downward (k : ℕ) (H E T : ℝ) : ℕ → ℝ
  | 0 => T
  | d+1 =>
    let j := k-(d+1)
    nextT j (count k (j+1) * H) (downward k H E T d) (outputs k H E j)

def inputs (k : ℕ) (H E T : ℝ) (j : ℕ) := downward k H E T (k-j)

def errors (n k : ℕ) (H E T : ℝ) : ℕ → ℝ × ℝ
  | 0 => (tauR * (count k 0 * H), gain n 0 * (tauR * (count k 0 * H)))
  | j+1 =>
    let prev := errors n k H E T j
    let h := count k (j+1) * H
    let t := inputs k H E T (j+1)
    (nextV h t (outputs k H E j) prev.1, nextRho n j h t prev.1 prev.2)

def pass (n k : ℕ) (H E T : ℝ) : Profile :=
  fun j => ⟨E, inputs k H E T j, outputs k H E j, (errors n k H E T j).1,
    (errors n k H E T j).2⟩

variable {n k j : ℕ} {H E T : ℝ}

theorem inputs_root (k : ℕ) (H E T : ℝ) : inputs k H E T k = T := by
  rw [inputs, Nat.sub_self, downward]

theorem inputs_child (hj : j < k) (H E T : ℝ) :
    inputs k H E T j =
      nextT j (count k (j+1) * H) (inputs k H E T (j+1)) (outputs k H E j) := by
  unfold inputs
  rw [show k-j = k-(j+1)+1 by omega, downward]
  simp only [show k - (k - (j+1) + 1) = j by omega]

theorem pass_upper (n k : ℕ) (H E T : ℝ) : Upper n k H E T (pass n k H E T) :=
  ⟨(inputs_root ..).symm.le, le_rfl, le_rfl, le_rfl, fun _ _ => le_rfl,
    fun _ hj => (inputs_child hj ..).symm.le, fun _ _ => le_rfl, fun _ _ => le_rfl⟩

theorem zero_law (n k : ℕ) : Law n k 0 (fun _ => ⟨0,0,0,0,0⟩) := by
  refine ⟨fun _ _ => ⟨le_rfl,le_rfl,le_rfl,le_rfl,le_rfl⟩, ?_, ?_⟩
  · constructor <;> simp
  · intro i _
    constructor <;> simp [nextU, nextT, nextV, nextRho, gap, splitNoise]

theorem pass_pos (n : ℕ) (hj : j ≤ k) (hh : 0 ≤ H) (he : 0 ≤ E) (ht : 0 ≤ T) :
    Positive (pass n k H E T j) := by
  have h := (zero_law n k).below (pass_upper n k H E T) hh he ht
  exact ⟨he, h.T _ hj, h.U _ hj, h.V _ hj, h.ρ _ hj⟩

theorem pass_law (n k : ℕ) (hh : 0 ≤ H) (he : 0 ≤ E) (ht : 0 ≤ T) :
    Law n k H (pass n k H E T) :=
  ⟨fun _ hj => pass_pos n hj hh he ht, ⟨le_rfl,le_rfl,le_rfl⟩,
   fun _ hj => ⟨rfl,le_rfl,(inputs_child hj ..).le,le_rfl,le_rfl⟩⟩

theorem pass_mono (n k : ℕ) {h e t : ℝ} (hh : 0 ≤ h) (he : 0 ≤ e) (ht : 0 ≤ t)
    (hh' : h ≤ H) (he' : e ≤ E) (ht' : t ≤ T) :
    Below k (pass n k h e t) (pass n k H E T) :=
  (pass_law n k hh he ht).below (pass_upper ..) hh' he' ((inputs_root ..).trans_le ht')

theorem Law.passes {a : Profile} (ha : Law n k 1 a) (he : (a k).E ≤ E) (ht : (a k).T ≤ T) :
    Below k a (pass n k 1 E T) := ha.below (pass_upper ..) le_rfl he ht

end

end FalconQ64.Math.FullExpansion.Level
