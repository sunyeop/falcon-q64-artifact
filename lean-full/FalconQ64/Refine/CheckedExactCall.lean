/-
The original public signer and the same API driven from a labeled row.
This comparison includes the exact arithmetic failure event and requires
neither regularity of reconstruction nor independent SHAKE outputs.
-/
import FalconQ64.Refine.CheckedExact

set_option autoImplicit false

namespace FalconQ64.Refine.CheckedExact

open FalconQ64.Spec
open FalconQ64.Math.CheckedCalls
open RustQueries (Reply)
open CheckedOutput (need outcomes)

/-- On a completed call the specification based on directStreamAttempt
reports the same bytes and count. Later arithmetic errors are irrelevant. -/
theorem labels_returned (X : List ℕ → ℕ → ℕ) (t : Storage.ExpandedKey)
    (I : SignLoop.SignInput) (y : Reply)
    (hy : response X t I (labels X t I) = some y) :
    reply (outcomes X t I (need t)) = y := by
  let zs := labels X t I
  let f := trial X t I zs
  let m := count X t I zs
  let g := outcomes X t I (need t)
  have hs : ¬ fault X t I (zs m) := by
    intro h
    have he := (response_none X t I zs).mpr h
    cases he.symm.trans hy
  rw [response, ite_eq_right hs] at hy
  obtain ⟨hm, hstop, hprev⟩ := firstStop_spec f
  have eg (j : ℕ) (hj : j ≤ m) : f j = g j := by
    have hnf : ¬ fault X t I (zs j) := by
      rcases hj.eq_or_lt with rfl | hj
      · exact hs
      intro h
      have hr := hprev j hj
      unfold f at hr
      rw [trial, ite_eq_left h] at hr
      cases hr
    unfold f
    rw [trial, ite_eq_right hnf]
    rfl
  have hg : firstStop g = m := by
    refine firstStop_eq g m hm ?_ ?_
    · rw [← eg m le_rfl]
      exact hstop
    · intro j hj
      exact (eg j hj.le).symm.trans (hprev j hj)
  change reply g = y
  rw [reply, hg, ← eg m le_rfl]
  exact Option.some.inj hy

end FalconQ64.Refine.CheckedExact

namespace FalconQ64.Refine.FullRust.Public

open Aeneas Aeneas.Std Result falcon_scalar
open FalconQ64.Spec
open FalconQ64.Spec.DirectSigner (XofStreams ClearOk)
open FalconQ64.Math.CheckedCalls
open CheckedOutput (need labelRow labelRow_get label_supported)
open CheckedExact (labels Hashes count response fault)
open RustQueries (Reply)

variable {Ω : Type} {n : ℕ} (p : Public Ω n)

def reachedHashes (ω : Ω) (pre : List Reply) : Prop :=
  let t := (p.experiment.key ω).mathKey.t
  let I := (p.ask ω pre).input t
  Hashes p.X t I (labels p.X t I)

noncomputable def labeledReply (ω : Ω) (pre : List Reply) : Option Reply :=
  let t := (p.experiment.key ω).mathKey.t
  let I := (p.ask ω pre).input t
  response p.X t I (labels p.X t I)

theorem reachedHashes_of_terminates (hX : XofStreams p.X) (ω : Ω) (pre : List Reply)
    (ht : Math.QueryHash.Terminates (p.experiment.returned ω) p.X (p.experiment.M ω pre)) :
    p.reachedHashes ω pre := by
  let k := p.experiment.key ω
  intro i hi
  have hi' := lt_of_le_of_lt hi (CheckedExact.count_lt _ _ _ _)
  exact ht _ (salt_supported k (label_supported k p.X hX (p.ask ω pre) i hi'))

/-- A fully explicit prediction for the real Rust return, including
counter exhaustion and the checked computation that can fail. -/
theorem original_exact (hX : XofStreams p.X) (hc : ClearOk) (ω : Ω) (pre : List Reply)
    (hh : p.reachedHashes ω pre) :
    let k := p.experiment.key ω
    let t := k.mathKey.t
    let a := p.ask ω pre
    let I := a.input t
    CheckedOutput.execute (p.input ω).raw a = p.labeledReply ω pre ∧
    (p.labeledReply ω pre = none → WithSource.FaultAt signing.pseudorandom_stream
      (p.input ω).raw a (count p.X t I (labels p.X t I))) := by
  intro k t a I
  obtain ⟨v, hv, _, hk⟩ := key_entry p.preparation (p.input ω)
  have e := CheckedExact.original k p.X hX hc a hh
  have h := e.result hX _ v hv hk
  rw [WithSource.execute_original] at h
  exact h

/-- A missing deterministic operational reply is exactly the specified
reconstruction error. It propagates through the actual public function. -/
theorem original_fault (hX : XofStreams p.X) (hc : ClearOk) (ω : Ω) (pre : List Reply)
    (hh : p.reachedHashes ω pre) :
    let t := (p.experiment.key ω).mathKey.t
    let a := p.ask ω pre
    let I := a.input t
    let zs := labels p.X t I
    let raw := (p.input ω).raw
    (CheckedOutput.execute raw a = none ↔ fault p.X t I (zs (count p.X t I zs))) ∧
    (CheckedOutput.execute raw a = none ↔ ∃ v,
      preparation.prepare_key_q64 raw = ok (some v) ∧
      signing.sign_prepared v.slice a.ctx a.msg a.seed = fail .integerOverflow) := by
  intro t a I zs raw
  obtain ⟨he, hf⟩ := p.original_exact hX hc ω pre hh
  refine ⟨?_, ?_⟩
  · rw [he]
    exact CheckedExact.response_none _ _ _ _
  · constructor
    · intro h
      obtain ⟨v, _, _, _, hv, _, _, _, _, hfail⟩ := hf (he.symm.trans h)
      exact ⟨v, hv, hfail⟩
    · rintro ⟨v, hv, hfail⟩
      cases hur : CheckedOutput.execute raw a with
      | none => rfl
      | some y =>
        obtain ⟨v', _, _, _, _, hv', _, _, _, _, hr, _⟩ :=
          CheckedOutput.execute_eq_some.mp hur
        have ev := Option.some.inj (Result.ok_injective (hv.symm.trans hv'))
        subst v'
        exact (vis_not_ok (hfail.symm.trans hr)).elim

/-- Exact comparison for the reader supplied to the independent model,
on the row of bytes determined by the original SHAKE labels. -/
theorem api_labeled (hX : XofStreams p.X) (hc : ClearOk) (read : p.Reader)
    (ω : Ω) (pre : List Reply) (hh : p.reachedHashes ω pre) :
    let t := (p.experiment.key ω).mathKey.t
    p.api read ω pre (labelRow p.X t (p.ask ω pre) (need t)) = p.labeledReply ω pre := by
  intro t
  let k := p.experiment.key ω
  let a := p.ask ω pre
  let I := a.input t
  let row := labelRow p.X t a (need t)
  have hr : CheckedExact.Evaluates (WithSource.fromRow read.get row) k p.X a
      (labels p.X t I) := by
    apply CheckedExact.supplied k p.X hX hc a read.get row _ hh
    intro i hi
    have hi' := lt_of_le_of_lt hi (CheckedExact.count_lt _ _ _ _)
    refine ⟨labelRow_get _ _ _ _ _ hi', ?_,
      read.delivers ω _ (label_supported k p.X hX a i hi')⟩
    exact (SignLoop.prefixBytes_length _ _).ge
  obtain ⟨v, hv, _, hk⟩ := key_entry p.preparation (p.input ω)
  exact (hr.result hX _ v hv hk).1

end FalconQ64.Refine.FullRust.Public
