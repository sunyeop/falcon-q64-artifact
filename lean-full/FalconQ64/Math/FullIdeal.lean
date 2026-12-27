/-
Integer oracle for the full paper. Its arguments are the four
polynomials, the public XOF and the adversary. The sampling path uses
the exact Gaussian and the signature test uses integer reconstruction.
There is no expanded signing key or stored leaf in this experiment.
-/
import FalconQ64.Math.FullIdealMass
import FalconQ64.Math.FullRetryHash

set_option autoImplicit false

namespace FalconQ64.Math.FullIdeal

open FalconQ64.Spec FalconQ64.Spec.PathDist FalconQ64.Spec.SignLoop
open FalconQ64.Spec.KeyDomain (Poly encodePublic publicKey logn)
open FalconQ64.Spec.Output (CandidateOutcome integerOutcome)
open FalconQ64.Spec.DirectSigner (saltLen)
open FalconQ64.Spec.Walk (histVec)
open FalconQ64.Math.GateEvents FalconQ64.Math.CandidateDist
open FalconQ64.Math.QueryRetry.Decoder (ofTarget)
open FalconQ64.Math.FullQueryProcess (Requests)
open FalconQ64.Refine.RustQueries (Reply)
open scoped ENNReal

/-- An exact basis does not include an encoded or an expanded key. -/
structure Basis (n : ℕ) where
  f : Poly n
  g : Poly n
  F : Poly n
  G : Poly n

abbrev Xof := List ℕ → ℕ → ℕ
abbrev Pair := List ℕ × List ℕ
abbrev Verify := List ℕ → Pair → List ℕ → Prop

variable {n : ℕ} {K R : Type}

/-- Conversion of a successfully decoded target to a vector. -/
def point (n : ℕ) (xs : List ℕ) : Fin n → Fin 12289 :=
  fun i => ⟨xs.getD i.val 0 % 12289, Nat.mod_lt _ (by decide)⟩

theorem point_ofTarget (c : Fin n → Fin 12289) : point n (ofTarget c) = c := by
  funext i
  apply Fin.ext
  simp [point, ofTarget, List.getD, i.isLt, Nat.mod_eq_of_lt (c i).isLt]

namespace Basis

variable (b : Basis n)

def pk : List ℕ :=
  encodePublic (logn n) (List.ofFn (publicKey n b.f b.g))

/-- The ordered pair consists of message and context. -/
def representative (X : Xof) (x : Pair) : List ℕ :=
  prefixBytes (X (prefixBytes (X b.pk) 64 ++ [0, x.2.length] ++ x.2 ++ x.1)) 64

def finish (r : List ℕ) (c : Fin n → Fin 12289) (zs : List ℤ) : CandidateOutcome :=
  integerOutcome (Storage.degreeOf (logn n)) (logn n) r b.f b.g b.F b.G
    (a0Of b.F c) (a1Of b.f c) (histVec n zs).1 (histVec n zs).2

noncomputable def atPoint (r : List ℕ) (c : Fin n → Fin 12289) : PMF CandidateOutcome :=
  (distP b.f b.g b.F b.G (targetOf b.f b.F c)).map (b.finish r c)

/-- Each attempt draws a fresh salt. The decoder uses the unbounded
stream. Termination excludes the first branch at every queried input. -/
noncomputable def attempt (X : Xof) (M : List ℕ) : PMF CandidateOutcome :=
  (streamDist saltLen).bind fun r =>
    match hashToPointUnbounded n (X (r ++ M)) with
    | none => PMF.pure .retry
    | some xs => b.atPoint r (point n xs)

theorem no_failure (X : Xof) (M : List ℕ) : b.attempt X M .arithmeticFailure = 0 := by
  rw [PMF.apply_eq_zero_iff]
  intro h
  obtain ⟨r, _, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
  split at hr
  · simp at hr
  · obtain ⟨zs, _, he⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
    simp only [finish, integerOutcome] at he
    split at he <;> contradiction

end Basis

/-- No entropy or signing key is passed to a public policy. -/
structure Policy (R : Type) where
  ask : List ℕ → R → List Reply → Pair
  stop : List ℕ → R → List Reply → Bool
  guess : List ℕ → R → List Reply → Option (Pair × List ℕ)

def Policy.wins (a : Policy R) (pk : List ℕ) (r : R) (v : Verify) (ys : List Reply) : Prop :=
  ∃ x sig, a.guess pk r ys = some (x, sig) ∧
    (¬ ∃ i < ys.length, a.ask pk r (ys.take i) = x) ∧ v pk x sig

/-- The key and caller coins are drawn once and held fixed across calls. -/
structure Game (K R : Type) (n : ℕ) where
  key : K → Basis n
  policy : Policy R
  X : Xof

namespace Game

variable (g : Game K R n)

def message (ω : K × R) (ys : List Reply) : List ℕ :=
  let b := g.key ω.1
  b.representative g.X (g.policy.ask b.pk ω.2 ys)

noncomputable def attempts (ω : K × R) : Requests :=
  fun ys => (g.key ω.1).attempt g.X (g.message ω ys)

def stop (ω : K × R) := g.policy.stop (g.key ω.1).pk ω.2

def forges (v : Verify) : Set ((K × R) × List Reply) :=
  {z | g.policy.wins (g.key z.1.1).pk z.1.2 v z.2}

/-- The ideal forgery probability with outer randomness fixed. -/
noncomputable def conditional (q : ℕ) (v : Verify) (ω : K × R) : ℝ :=
  event (g.attempts ω) (g.stop ω) q {ys | (ω, ys) ∈ g.forges v}

/-- Average over the common law of the keys and private random tapes. -/
noncomputable def success (μ : PMF (K × R)) (q : ℕ) (v : Verify) : ℝ :=
  ∑' ω, dens μ ω * g.conditional q v ω

end Game

end FalconQ64.Math.FullIdeal
