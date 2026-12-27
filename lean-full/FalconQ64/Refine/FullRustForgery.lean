/-
Theorem 5 instantiated at the forgery event. The adversary sees the encoded
public key, its own coins and past replies. The signing entropy is private.
Freshness concerns the message and context of every completed request,
including a request answered with failure.
-/
import FalconQ64.Refine.FullRustGuarantee

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust.Forgery

open Aeneas Aeneas.Std
open FalconQ64.Spec FalconQ64.Spec.KeyDomain FalconQ64.Spec.PathDist
open FalconQ64.Spec.DirectSigner (ShakeRefines prepXof XofStreams ClearOk bytesOf)
open FalconQ64.Math.ForgeryBound (lamTable)
open FalconQ64.Cert.FullQueryLoss (lossLimit)
open FalconQ64.Refine.RustQueries (Reply)

/-- The pair is ordered as (message, context) in the forgery game. -/
abbrev MessageContext := List ℕ × List ℕ

structure Query where
  msg : Slice Std.U8
  ctx : Slice Std.U8
  valid : ctx.length < 256

def Query.pair (x : Query) : MessageContext := (bytesOf x.msg.val, bytesOf x.ctx.val)

/-- The adversary never supplies the 40 bytes of signing entropy. -/
def Query.request (x : Query) (seed : Std.Array Std.U8 40#usize) : CheckedOutput.Request :=
  ⟨x.ctx, x.msg, seed, x.valid⟩

structure Guess where
  query : Query
  signature : Slice Std.U8

/-- A common predicate on the encoded public key, message-context pair
and alleged signature. It has no access to the signing oracle's identity. -/
abbrev Verifier := List ℕ → MessageContext → List ℕ → Prop

/-- The output may be absent. The stop predicate may already be true at
the empty history, and the query budget also forces stopping. -/
structure Adversary (R : Type) where
  ask : List ℕ → R → List Reply → Query
  stop : List ℕ → R → List Reply → Bool
  output : List ℕ → R → List Reply → Option Guess

variable {K R : Type} {n : ℕ}

namespace Adversary

variable (a : Adversary R) (pk : List ℕ) (r : R)

/-- Reconstruct the i-th query from the i replies available just before
it. A reply records a signature or failure together with the retry count. -/
def Asked (ys : List Reply) (x : MessageContext) : Prop :=
  ∃ i < ys.length, (a.ask pk r (ys.take i)).pair = x

@[simp] theorem not_asked_nil (x : MessageContext) : ¬ a.Asked pk r [] x := by
  simp [Asked]

theorem asked_append (ys : List Reply) (y : Reply) (x : MessageContext) :
    a.Asked pk r (ys ++ [y]) x ↔ a.Asked pk r ys x ∨ (a.ask pk r ys).pair = x := by
  constructor
  · rintro ⟨i, hi, hx⟩
    rw [List.length_append, List.length_singleton] at hi
    rw [List.take_append_of_le_length (by omega : i ≤ ys.length)] at hx
    rcases lt_or_eq_of_le (by omega : i ≤ ys.length) with hl | rfl
    · exact Or.inl ⟨i, hl, hx⟩
    · exact Or.inr (by simpa using hx)
  · rintro (⟨i, hi, hx⟩ | hx)
    · exact ⟨i, by simp; omega, by rw [List.take_append_of_le_length hi.le]; exact hx⟩
    · exact ⟨ys.length, by simp, by simpa using hx⟩

/-- No later output may claim freshness for a failed request, irrespective
of the retry count or any following replies. -/
theorem asked_failed (ys zs : List Reply) (j : ℕ) :
    a.Asked pk r (ys ++ (none, j) :: zs) (a.ask pk r ys).pair :=
  ⟨ys.length, by simp, by simp⟩

def Wins (verify : Verifier) (ys : List Reply) : Prop :=
  ∃ guess, a.output pk r ys = some guess ∧
    ¬ a.Asked pk r ys guess.query.pair ∧
    verify pk guess.query.pair (bytesOf guess.signature.val)

theorem failed_replay_loses (verify : Verifier) (ys zs : List Reply) (j : ℕ)
    (guess : Guess) (hout : a.output pk r (ys ++ (none, j) :: zs) = some guess)
    (hpair : guess.query.pair = (a.ask pk r ys).pair) :
    ¬ a.Wins pk r verify (ys ++ (none, j) :: zs) := by
  rintro ⟨g, hg, fresh, _⟩
  have he := Option.some.inj (hg.symm.trans hout)
  subst g
  rw [hpair] at fresh
  exact fresh (a.asked_failed pk r ys zs j)

end Adversary

/-- K includes any private signing entropy and the key draw. R is sampled
independently of K. A point mass gives a fixed key or deterministic caller. -/
structure Game (K R : Type) (n : ℕ) where
  secrets : PMF K
  coins : PMF R
  X : List ℕ → ℕ → ℕ
  preparation : ShakeRefines (prepXof X)
  key : K → KeyInput n X
  seed : K → ℕ → Std.Array Std.U8 40#usize
  adversary : Adversary R

namespace Game

variable (g : Game K R n)

/-- The very public key whose hash is registered with the secret key. -/
def pk (s : K) : List ℕ :=
  encodePublic (logn n) (List.ofFn (publicKey n (g.key s).f (g.key s).g))

theorem registered (s : K) :
    storedHash n (bytesOf (g.key s).raw.val) = prepXof g.X (g.pk s) 64 :=
  (g.key s).hash

noncomputable def world : PMF (K × R) :=
  g.secrets.bind fun s => g.coins.map (Prod.mk s)

/-- A public coin draw cannot encode extra information about the key. -/
theorem world_apply (s : K) (r : R) :
    g.world (s, r) = g.secrets s * g.coins r := by
  classical
  rw [world, PMF.bind_apply, tsum_eq_single s, PMF.map_apply, tsum_eq_single r]
  · simp
  · intro r' hr'
    simp [Ne.symm hr']
  · intro s' hs'
    rw [PMF.map_apply]
    have h : ∀ r', (s, r) ≠ (s', r') := fun _ he => hs' (Prod.mk.inj he).1.symm
    simp [h]

noncomputable def api : Public (K × R) n where
  coins := g.world
  X := g.X
  preparation := g.preparation
  input := fun w => g.key w.1
  ask := fun w ys => (g.adversary.ask (g.pk w.1) w.2 ys).request (g.seed w.1 ys.length)
  stop := fun w => g.adversary.stop (g.pk w.1) w.2

/-- Equality on the public inputs preserves every adversarial action.
The signer may use different secret entropy in the two worlds. -/
theorem same_public_view (s t : K) (he : g.pk s = g.pk t) (r : R) (ys : List Reply) :
    let a := g.api.ask (s,r) ys
    let b := g.api.ask (t,r) ys
    a.msg = b.msg ∧ a.ctx = b.ctx ∧ g.api.stop (s,r) ys = g.api.stop (t,r) ys ∧
      g.adversary.output (g.pk s) r ys = g.adversary.output (g.pk t) r ys := by
  simp only [api, Query.request, he, and_self]

theorem asked_iff (w : K × R) (ys : List Reply) (x : MessageContext) :
    g.adversary.Asked (g.pk w.1) w.2 ys x ↔
      ∃ i < ys.length, let a := g.api.ask w (ys.take i)
                       (bytesOf a.msg.val, bytesOf a.ctx.val) = x := Iff.rfl

def forges (verify : Verifier) : Set ((K × R) × List Reply) :=
  {x | g.adversary.Wins (g.pk x.1.1) x.1.2 verify x.2}

/-- A win requires an accepted guess and a fresh pair. The verification
key and all requests are those of the public experiment. -/
theorem forges_iff (verify : Verifier) (w : K × R) (ys : List Reply) :
    (w, ys) ∈ g.forges verify ↔
      ∃ guess, g.adversary.output (g.pk w.1) w.2 ys = some guess ∧
        (∀ i < ys.length, let a := g.api.ask w (ys.take i)
                          (bytesOf a.msg.val, bytesOf a.ctx.val) ≠ guess.query.pair) ∧
        verify (g.pk w.1) guess.query.pair (bytesOf guess.signature.val) := by
  simp only [forges, Set.mem_ofPred_eq, Adversary.Wins, g.asked_iff, not_exists, not_and]

theorem same_public_event (verify : Verifier) (s t : K) (he : g.pk s = g.pk t)
    (r : R) (ys : List Reply) :
    ((s,r), ys) ∈ g.forges verify ↔ ((t,r), ys) ∈ g.forges verify := by
  simp only [forges, Set.mem_ofPred_eq, he]

/-- A completed forgery. An evaluation error is charged separately in
the stronger event used by the transfer. -/
def completed (verify : Verifier) : Set (Option ((K × R) × List Reply)) :=
  {y | ∃ x ∈ g.forges verify, y = some x}

@[simp] theorem none_not_completed (verify : Verifier) : none ∉ g.completed verify := by
  simp [completed]

@[simp] theorem some_completed (verify : Verifier) (x : (K × R) × List Reply) :
    some x ∈ g.completed verify ↔ x ∈ g.forges verify := by
  constructor
  · rintro ⟨y, hy, he⟩
    exact (Option.some.inj he).symm ▸ hy
  · exact fun hx => ⟨x, hx, rfl⟩

theorem completed_le (verify : Verifier) (μ : PMF (Option ((K × R) × List Reply))) :
    prob μ (g.completed verify) ≤ prob μ (Public.includeErrors (g.forges verify)) := by
  apply Math.TargetCoset.a6_prob_mono
  rintro y ⟨x, hx, rfl⟩ z hz
  exact Option.some.inj hz ▸ hx

/-- Theorem 5 for this adversary and the common verification predicate.
The left side includes every missing execution witness. -/
theorem theorem5 (hn : n = 512 ∨ n = 1024) (hX : XofStreams g.X) (hc : ClearOk)
    (h : g.api.Assumptions) (read : g.api.Reader) (q : ℕ) (hq : q ≤ 2^64)
    (verify : Verifier) (lam : ℝ) (hlam : lam ∈ Set.Icc 0 (lamTable n))
    (hideal : prob (g.api.experiment.idealQueries h q) (g.forges verify) ≤ (2 : ℝ)^(-lam)) :
    prob (g.api.queries read q) (Public.includeErrors (g.forges verify)) ≤
      (2 : ℝ)^(-(lam - lossLimit n)) :=
  g.api.theorem5 hn hX hc h read q hq (g.forges verify) lam hlam hideal

theorem forgery_bound (hn : n = 512 ∨ n = 1024) (hX : XofStreams g.X) (hc : ClearOk)
    (h : g.api.Assumptions) (read : g.api.Reader) (q : ℕ) (hq : q ≤ 2^64)
    (verify : Verifier) (lam : ℝ) (hlam : lam ∈ Set.Icc 0 (lamTable n))
    (hideal : prob (g.api.experiment.idealQueries h q) (g.forges verify) ≤ (2 : ℝ)^(-lam)) :
    prob (g.api.queries read q) (g.completed verify) ≤ (2 : ℝ)^(-(lam - lossLimit n)) :=
  (g.completed_le verify _).trans (g.theorem5 hn hX hc h read q hq verify lam hlam hideal)

theorem theorem5_512 (e : Game K R 512) (hX : XofStreams e.X) (hc : ClearOk)
    (h : e.api.Assumptions) (read : e.api.Reader) (q : ℕ) (hq : q ≤ 2^64)
    (verify : Verifier) (lam : ℝ) (hlam : lam ∈ Set.Icc 0 128)
    (hideal : prob (e.api.experiment.idealQueries h q) (e.forges verify) ≤ (2 : ℝ)^(-lam)) :
    prob (e.api.queries read q) (e.completed verify) ≤ (2 : ℝ)^(-(lam - 198/1000)) :=
  e.forgery_bound (Or.inl rfl) hX hc h read q hq verify lam hlam hideal

theorem theorem5_1024 (e : Game K R 1024) (hX : XofStreams e.X) (hc : ClearOk)
    (h : e.api.Assumptions) (read : e.api.Reader) (q : ℕ) (hq : q ≤ 2^64)
    (verify : Verifier) (lam : ℝ) (hlam : lam ∈ Set.Icc 0 256)
    (hideal : prob (e.api.experiment.idealQueries h q) (e.forges verify) ≤ (2 : ℝ)^(-lam)) :
    prob (e.api.queries read q) (e.completed verify) ≤ (2 : ℝ)^(-(lam - 560/1000)) :=
  e.forgery_bound (Or.inr rfl) hX hc h read q hq verify lam hlam hideal

end Game
end FalconQ64.Refine.FullRust.Forgery
