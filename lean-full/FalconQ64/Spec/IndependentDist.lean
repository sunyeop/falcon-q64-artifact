/-
Independent 80-bit SamplerZAC. The byte-level pair loop is deterministic.
The model of its output law is a sequence of draws with fresh inputs and
parameters chosen from earlier pairs. The equality of the two laws is proved
in Math/IndependentBlockDist.lean.
-/
import FalconQ64.Spec.IndependentGroup
import Mathlib.Logic.Equiv.Fin.Basic

set_option autoImplicit false

namespace FalconQ64.Spec.IndependentGroup

open FalconQ64.Spec.DirectGroup (Policy drawParams scaledSquareOf scaleOf uniformPMF)

/-- High 16 bits and low 64 bits of a single draw. -/
abbrev Input80 := Fin (2 ^ 16) × Fin (2 ^ 64)

/-- Inputs listed in draw order, one per position. -/
abbrev Inputs64 := Fin 64 → Input80

/-- The first 128 bytes contain all the high parts in order. The remaining
512 bytes contain the corresponding low words, also in order. -/
def decodeBlock (b : Block640) : Inputs64 := fun i =>
  (⟨prefixOf b i, prefixOf_lt b i⟩, ⟨lowWord b i, lowWord_lt b i⟩)

/-- The integer represented by the two parts of a draw. -/
def pack80 : Input80 ≃ Fin (2 ^ 80) :=
  (finProdFinEquiv (m := 2 ^ 16) (n := 2 ^ 64)).trans (finCongr (by norm_num))

theorem pack80_val (x : Input80) : (pack80 x).val = 2 ^ 64 * x.1.val + x.2.val := by
  change x.2.val + 2 ^ 64 * x.1.val = _
  exact Nat.add_comm _ _

/-- Execute the first `t` pair slots in order. A pair receives both centers
and its isigma word before either output is revealed. -/
def runSteps (deg : Degree) (π : Policy) (b : Block640) : ℕ → List ℤ
  | 0 => []
  | t + 1 =>
    let s := runSteps deg π b t
    let p := π s
    let r := pair deg p.isigma p.c0 p.c1 t b
    s ++ [r.1, r.2]

def runBlock (deg : Degree) (π : Policy) (b : Block640) : List ℤ := runSteps deg π b 32

theorem runSteps_length (deg : Degree) (π : Policy) (b : Block640) :
    ∀ t, (runSteps deg π b t).length = 2 * t
  | 0 => rfl
  | t + 1 => by
    simp only [runSteps, List.length_append, runSteps_length deg π b t, List.length_cons,
      List.length_nil]
    ring

theorem runBlock_length (deg : Degree) (π : Policy) (b : Block640) :
    (runBlock deg π b).length = 64 := runSteps_length deg π b 32

/-- Integer result at parameters `(isigma, center)` and a given 80-bit input. -/
def drawInput (deg : Degree) (h : ℕ × ℕ) (x : Input80) : ℤ :=
  oneCore deg h.2 x.1 (scaledSquareOf h.1) (scaleOf h.1) x.2

/-- One draw with a fresh uniform 80-bit input. -/
noncomputable def K (deg : Degree) (h : ℕ × ℕ) : PMF ℤ :=
  (uniformPMF Input80).map (drawInput deg h)

noncomputable def blockKernel (deg : Degree) (π : Policy) : PathDist.Kernel ℤ :=
  fun pre => K deg (drawParams π pre)

noncomputable def blockDist (deg : Degree) (π : Policy) : PMF (List ℤ) :=
  PathDist.seqDist (blockKernel deg π) 64 []

noncomputable def uniformBlock : PMF Block640 := uniformPMF Block640

end FalconQ64.Spec.IndependentGroup
