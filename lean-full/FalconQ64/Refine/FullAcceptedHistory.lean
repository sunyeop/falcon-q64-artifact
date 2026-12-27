/-
Each completed response is attached to the message chosen after the
preceding public observations. An ordinary failure is kept in that
prefix, even when the next request uses the same message.
-/
import FalconQ64.Math.FullAcceptedHistory
import FalconQ64.Math.FullSignature
import FalconQ64.Refine.FullLabels
import FalconQ64.Refine.ByteOriginal

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust

open FalconQ64.Spec FalconQ64.Spec.PathDist
open FalconQ64.Spec.DirectSigner (XofStreams ClearOk)
open FalconQ64.Math.FullAccepted (Valid Throughout)
open FalconQ64.Math.FullQueryProcess (feedback queryTapes lastCounter)
open FalconQ64.Math.FullRetry (rowDist)
open FalconQ64.Refine.RustQueries (Reply)
open CheckedExact (response rowAt)

variable {Ω K R : Type} {n : ℕ}

namespace Accepted

open Aeneas.Std falcon_scalar

/-- The published tests and a unique decoded coefficient vector
obtained by parsing the transmitted bytes. -/
structure Parsed (h : Fin n → ZMod 12289) (X : Math.FullIdeal.Xof)
    (M sig : List ℕ) : Prop where
  valid : Valid h X M sig
  reads :
    let r := (sig.drop 1).take DirectSigner.saltLen
    ∃ c : Fin n → Fin 12289,
      SignLoop.hashToPointUnbounded n (X (r ++ M)) = some (Math.QueryRetry.Decoder.ofTarget c) ∧
      ∃! s₂ : KeyDomain.Poly n, Math.FullSignature.decode n sig = some (List.ofFn s₂) ∧
        Output.paperGates (Storage.degreeOf (KeyDomain.logn n)) (List.ofFn (Math.FullIdeal.recover h c s₂)) (List.ofFn s₂) = true

theorem parsed {h : Fin n → ZMod 12289} {X : Math.FullIdeal.Xof} {M sig : List ℕ}
    (hv : Valid h X M sig) : Parsed h X M sig := ⟨hv, Math.FullSignature.public_reads hv⟩

/-- Immediate consequence for original Rust results, independently
of the law of the keys, adversary or signing entropy. -/
def Decodable {X : Math.FullIdeal.Xof} (x : KeyInput n X)
    (k : RustForgery.PreparedKey n) (h : Fin n → ZMod 12289) : Prop :=
  ∀ (a : CheckedOutput.Request) (v sig : alloc.vec.Vec Aeneas.Std.U8),
    falcon_scalar.preparation.prepare_key_q64 x.raw = Result.ok (some v) →
    falcon_scalar.signing.sign_prepared v.slice a.ctx a.msg a.seed = Result.ok (some sig) →
    let t := k.mathKey.t
    let I := a.input t
    CheckedExact.Hashes X t I (CheckedExact.labels X t I) →
      Parsed h X (x.basis.representative X (pair a)) (DirectSigner.bytesOf sig.val)

theorem Agreement.decodable {X : Math.FullIdeal.Xof} {x : KeyInput n X}
    {k : RustForgery.PreparedKey n} {h : Fin n → ZMod 12289} (ha : Agreement x k h) :
    Decodable x k h := by
  intro a v sig hv hs t I hh
  exact parsed (ha.original a v sig hv hs hh).1

private theorem row_supported {μ : PMF (List ℕ)} {row : List (List ℕ)}
    (hr : row ∈ (rowDist μ).support) (i : ℕ) (hi : i < 2^64) : rowAt row i ∈ μ.support := by
  have hl : row.length = lastCounter + 1 := seqDist_length _ _ _ _ hr
  have hj : i < row.length := by rw [hl]; unfold lastCounter; omega
  rw [rowAt, List.getElem?_eq_getElem hj]
  exact seqDist_supported _ _ _ _ hr i hj

/-- The public string checked at a given prefix uses the actual
message and context chosen at that prefix. -/
def Checks (h : Fin n → ZMod 12289) (X : Math.FullIdeal.Xof)
    (M : List Reply → List ℕ) (pre : List Reply) (y : Reply) : Prop :=
  y.2 < 2^64 ∧ ∀ sig, y.1 = some sig → Parsed h X (M pre) sig ∧ y.2 + 1 < 2^64

theorem fixed_history (p : Public Ω n) (ω : Ω) (h : Fin n → ZMod 12289)
    (ha : Agreement (p.input ω) (p.experiment.key ω) h)
    (q : ℕ) (ys : List Reply) (hy : some (ω, ys) ∈ (p.freshBytes q).support) :
    Throughout (Checks h p.X (fun pre =>
      (p.input ω).basis.representative p.X (pair (p.ask ω pre)))) ys := by
  rw [p.freshBytes_bind] at hy
  obtain ⟨u, _, hy⟩ := (PMF.mem_support_bind_iff _ _ _).mp hy
  obtain ⟨rows, hr, he⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
  obtain ⟨zs, hz, he⟩ := Option.map_eq_some_iff.mp he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  let k := p.experiment.key u
  let t := k.mathKey.t
  let f (pre : List Reply) (row : List (List ℕ)) :=
    response p.X t ((p.ask u pre).input t) (rowAt row)
  let P := Checks h p.X (fun pre => (p.input u).basis.representative p.X (pair (p.ask u pre)))
  refine (Math.FullAccepted.feedback_segment (P := P) f (p.stop u) rows ?_ hz).start
  intro pre row hm y huy
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
  have hs := seqDist_supported (fun _ => rowDist (tapes k 0)) q [] rows hr i hi
  let I := (p.ask u pre).input t
  have hm : y.2 = CheckedExact.count p.X t I (rowAt rows[i]) := by
    unfold f at huy
    rw [CheckedExact.response] at huy
    split at huy
    · contradiction
    · exact congrArg Prod.snd (Option.some.inj huy).symm
  constructor
  · rw [hm]
    exact CheckedExact.count_lt _ _ _ _
  · intro sig hsig
    have hey : f pre rows[i] = some (some sig, y.2) := by rw [← hsig]; exact huy
    have hsup := row_supported (μ := tapes k 0) (row := rows[i]) hs
    exact ⟨parsed (ha.fixed (p.ask u pre) (rowAt rows[i]) y.2 sig hsup hey),
      (trial_at t I (rowAt rows[i]) y.2 sig hey).2.1⟩

end Accepted

namespace Forgery.Game

/-- The same polynomial works for every accepted reply under the
ideal, uniform and deployed laws. -/
structure PublicReplies (g : Game K R n) (q : ℕ) (ω : K × R)
    (h : Fin n → ZMod 12289) : Prop where
  labels : Labels.Formatting (g.key ω.1) (g.api.experiment.key ω)
  decoded : Accepted.Decodable (g.key ω.1) (g.api.experiment.key ω) h
  accepted : Accepted.Agreement (g.key ω.1) (g.api.experiment.key ω) h
  ideal : ∀ ys, Math.FullIdeal.weight (g.integer.attempts ω) (g.integer.stop ω) q [] ys ≠ 0 →
    Throughout (fun pre y => ∃ sig, y.1 = some sig ∧ Accepted.Parsed h g.X (g.integer.message ω pre) sig) ys
  fresh : ∀ ys, some (ω, ys) ∈ (g.api.freshBytes q).support →
    Throughout (Accepted.Checks h g.X (g.integer.message ω)) ys
  deployed : ∀ ys, some (ω, ys) ∈ (g.api.deployed q).support →
    Throughout (Accepted.Checks h g.X (g.integer.message ω)) ys

theorem public_replies (g : Game K R n) (hX : XofStreams g.X) (hc : ClearOk)
    (q : ℕ) (ha : g.api.HashCalls q) (ω : K × R) :
    ∃ h, g.PublicReplies q ω h := by
  let x := g.key ω.1
  obtain ⟨h, hh⟩ := x.basis.public_equations x.conditions x.unit
  have he := Accepted.agreement (g.api.experiment.installed ω) hX hc h hh
  have hf := Accepted.fixed_history g.api ω h he q
  refine ⟨h, Labels.formatting (g.api.experiment.installed ω) hX, he.decodable, he, ?_, hf,
    fun ys hy => hf ys (g.api.deployed_byteSupport hX hc q ((g.api.hashCalls_iff q).mp ha) hy)⟩
  intro ys hy pre y post hys
  obtain ⟨sig, hsig, hv⟩ := Math.FullAccepted.ideal_history x.conditions.deg hh g.X
    (g.integer.message ω) (g.integer.stop ω) q ys hy pre y post hys
  exact ⟨sig, hsig, Accepted.parsed hv⟩

end Forgery.Game
end FalconQ64.Refine.FullRust
