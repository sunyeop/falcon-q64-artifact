/-
Public-key forgery with hash assumptions on supported requests only.
Both the ideal experiment and the fresh-stream experiment use the same
adaptive caller, the same stopping rule and the same verification test.
-/
import FalconQ64.Refine.CheckedForgery
import FalconQ64.Refine.CheckedAccounting
import FalconQ64.Refine.FullRustLocal

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust.Forgery.Game

open FalconQ64.Spec.PathDist
open FalconQ64.Spec.DirectSigner (XofStreams ClearOk bytesOf)
open FalconQ64.Refine.RustQueries (Reply)
open FalconQ64.Math.ForgeryBound (lamTable)
open FalconQ64.Cert.FullQueryLoss (lossLimit)

variable {K R : Type} {n : ℕ} (g : Game K R n)

/-- Freshness on a completed transcript rules out every earlier call
independently of its signature field and retry count. -/
theorem completed_fresh (verify : Verifier) (w : K × R) (ys : List Reply)
    (hw : some (w, ys) ∈ g.completed verify) :
    ∃ guess, g.adversary.output (g.pk w.1) w.2 ys = some guess ∧
      verify (g.pk w.1) guess.query.pair (bytesOf guess.signature.val) ∧
      ∀ pre y post, ys = pre ++ y :: post →
        let a := g.api.ask w pre
        (bytesOf a.msg.val, bytesOf a.ctx.val) ≠ guess.query.pair := by
  obtain ⟨guess, ho, hf, hv⟩ := (g.forges_iff verify w ys).mp
    ((g.some_completed verify (w, ys)).mp hw)
  refine ⟨guess, ho, hv, ?_⟩
  intro pre y post he
  have hi : pre.length < ys.length := by simp [he]
  simpa only [he, List.take_left] using hf pre.length hi

/-- The whole row supply is common to the completed calls. Each witness
is for the precise Rust request made at the corresponding public prefix. -/
theorem queries_fresh (read : g.api.Reader) (q : ℕ) (verify : Verifier)
    (w : K × R) (ys : List Reply) (hs : some (w, ys) ∈ (g.api.queries read q).support)
    (hw : some (w, ys) ∈ g.completed verify) :
    Public.Accounting q ys ∧
    ∃ (guess : Guess) (rows : List (List (List ℕ))), rows.length = q ∧
      g.adversary.output (g.pk w.1) w.2 ys = some guess ∧
      verify (g.pk w.1) guess.query.pair (bytesOf guess.signature.val) ∧
      ∀ pre y post, ys = pre ++ y :: post →
        let a := g.api.ask w pre
        g.api.stop w pre = false ∧ (bytesOf a.msg.val, bytesOf a.ctx.val) ≠ guess.query.pair ∧
        ∃ row, rows[pre.length]? = some row ∧
          WithSource.Operational (WithSource.fromRow read.get row) (g.key w.1).raw a y := by
  obtain ⟨guess, ho, hv, hf⟩ := g.completed_fresh verify w ys hw
  obtain ⟨ha, rows, hl, hc⟩ := g.api.service_accounting (g.api.freshService read) q w ys hs
  refine ⟨ha, guess, rows, hl, ho, hv, ?_⟩
  intro pre y post he
  obtain ⟨hn, row, hr, hcall⟩ := hc pre y post he
  rw [List.nil_append] at hn hcall
  exact ⟨hn, hf pre y post he, row, hr, WithSource.execute_eq_some.mp hcall⟩

/-- The same freshness condition holds at the original deterministic
signing entry point, even for a history containing failed responses. -/
theorem deployed_fresh (q : ℕ) (verify : Verifier)
    (w : K × R) (ys : List Reply) (hs : some (w, ys) ∈ (g.api.deployed q).support)
    (hw : some (w, ys) ∈ g.completed verify) :
    Public.Accounting q ys ∧
    ∃ guess, g.adversary.output (g.pk w.1) w.2 ys = some guess ∧
      verify (g.pk w.1) guess.query.pair (bytesOf guess.signature.val) ∧
      ∀ pre y post, ys = pre ++ y :: post →
        let a := g.api.ask w pre
        g.api.stop w pre = false ∧ (bytesOf a.msg.val, bytesOf a.ctx.val) ≠ guess.query.pair ∧
        CheckedOutput.Operational (g.key w.1).raw a y := by
  obtain ⟨guess, ho, hv, hf⟩ := g.completed_fresh verify w ys hw
  obtain ⟨ha, hc⟩ := g.api.deployed_calls q w ys hs
  refine ⟨ha, guess, ho, hv, ?_⟩
  intro pre y post he
  obtain ⟨hn, hcall⟩ := hc pre y post he
  exact ⟨hn, hf pre y post he, hcall⟩

/-- Every missing execution witness is charged as well. -/
theorem theorem5_on_calls (hn : n = 512 ∨ n = 1024) (hX : XofStreams g.X) (hc : ClearOk)
    (read : g.api.Reader) (q : ℕ) (hq : q ≤ 2^64) (h : g.api.OnCalls read q)
    (verify : Verifier) (lam : ℝ) (hlam : lam ∈ Set.Icc 0 (lamTable n))
    (hideal : prob (g.api.reference q) (g.forges verify) ≤ (2 : ℝ)^(-lam)) :
    prob (g.api.queries read q) (Public.includeErrors (g.forges verify)) ≤
      (2 : ℝ)^(-(lam - lossLimit n)) :=
  g.api.theorem5_on_calls hn hX hc read q hq h (g.forges verify) lam hlam hideal

/-- A completed forgery is a valid signature for a pair outside the
entire query history, including requests that received no signature. -/
theorem forgery_on_calls (hn : n = 512 ∨ n = 1024) (hX : XofStreams g.X) (hc : ClearOk)
    (read : g.api.Reader) (q : ℕ) (hq : q ≤ 2^64) (h : g.api.OnCalls read q)
    (verify : Verifier) (lam : ℝ) (hlam : lam ∈ Set.Icc 0 (lamTable n))
    (hideal : prob (g.api.reference q) (g.forges verify) ≤ (2 : ℝ)^(-lam)) :
    prob (g.api.queries read q) (g.completed verify) ≤ (2 : ℝ)^(-(lam - lossLimit n)) :=
  (g.completed_le verify _).trans (g.theorem5_on_calls hn hX hc read q hq h verify lam hlam hideal)

theorem theorem5_on_calls_512 (e : Game K R 512) (hX : XofStreams e.X) (hc : ClearOk)
    (read : e.api.Reader) (q : ℕ) (hq : q ≤ 2^64) (h : e.api.OnCalls read q)
    (verify : Verifier) (lam : ℝ) (hlam : lam ∈ Set.Icc 0 128)
    (hideal : prob (e.api.reference q) (e.forges verify) ≤ (2 : ℝ)^(-lam)) :
    prob (e.api.queries read q) (e.completed verify) ≤ (2 : ℝ)^(-(lam - 198/1000)) :=
  e.forgery_on_calls (Or.inl rfl) hX hc read q hq h verify lam hlam hideal

theorem theorem5_on_calls_1024 (e : Game K R 1024) (hX : XofStreams e.X) (hc : ClearOk)
    (read : e.api.Reader) (q : ℕ) (hq : q ≤ 2^64) (h : e.api.OnCalls read q)
    (verify : Verifier) (lam : ℝ) (hlam : lam ∈ Set.Icc 0 256)
    (hideal : prob (e.api.reference q) (e.forges verify) ≤ (2 : ℝ)^(-lam)) :
    prob (e.api.queries read q) (e.completed verify) ≤ (2 : ℝ)^(-(lam - 560/1000)) :=
  e.forgery_on_calls (Or.inr rfl) hX hc read q hq h verify lam hlam hideal

/-- The stream distinguisher may also charge execution errors. -/
theorem deployed_charged_on_calls (hn : n = 512 ∨ n = 1024) (hX : XofStreams g.X) (hc : ClearOk)
    (read : g.api.Reader) (q : ℕ) (hq : q ≤ 2^64) (h : g.api.OnCalls read q)
    (verify : Verifier) (lam : ℝ) (hlam : lam ∈ Set.Icc 0 (lamTable n))
    (hideal : prob (g.api.reference q) (g.forges verify) ≤ (2 : ℝ)^(-lam)) :
    prob (g.api.deployed q) (Public.includeErrors (g.forges verify)) ≤
      (2 : ℝ)^(-(lam - lossLimit n)) +
        g.api.streamAdvantage read q (Public.includeErrors (g.forges verify)) :=
  (g.api.deployed_event_le read q _).trans
    (add_le_add (g.theorem5_on_calls hn hX hc read q hq h verify lam hlam hideal) le_rfl)

/-- The original deterministic stream generator incurs the additional
advantage for exactly this event on completed replies. -/
theorem deployed_on_calls (hn : n = 512 ∨ n = 1024) (hX : XofStreams g.X) (hc : ClearOk)
    (read : g.api.Reader) (q : ℕ) (hq : q ≤ 2^64) (h : g.api.OnCalls read q)
    (verify : Verifier) (lam : ℝ) (hlam : lam ∈ Set.Icc 0 (lamTable n))
    (hideal : prob (g.api.reference q) (g.forges verify) ≤ (2 : ℝ)^(-lam)) :
    prob (g.api.deployed q) (g.completed verify) ≤
      (2 : ℝ)^(-(lam - lossLimit n)) + g.api.streamAdvantage read q (g.completed verify) :=
  (g.api.deployed_event_le read q _).trans
    (add_le_add (g.forgery_on_calls hn hX hc read q hq h verify lam hlam hideal) le_rfl)

theorem deployed_on_calls_512 (e : Game K R 512) (hX : XofStreams e.X) (hc : ClearOk)
    (read : e.api.Reader) (q : ℕ) (hq : q ≤ 2^64) (h : e.api.OnCalls read q)
    (verify : Verifier) (lam : ℝ) (hlam : lam ∈ Set.Icc 0 128)
    (hideal : prob (e.api.reference q) (e.forges verify) ≤ (2 : ℝ)^(-lam)) :
    prob (e.api.deployed q) (e.completed verify) ≤
      (2 : ℝ)^(-(lam - 198/1000)) + e.api.streamAdvantage read q (e.completed verify) :=
  e.deployed_on_calls (Or.inl rfl) hX hc read q hq h verify lam hlam hideal

theorem deployed_on_calls_1024 (e : Game K R 1024) (hX : XofStreams e.X) (hc : ClearOk)
    (read : e.api.Reader) (q : ℕ) (hq : q ≤ 2^64) (h : e.api.OnCalls read q)
    (verify : Verifier) (lam : ℝ) (hlam : lam ∈ Set.Icc 0 256)
    (hideal : prob (e.api.reference q) (e.forges verify) ≤ (2 : ℝ)^(-lam)) :
    prob (e.api.deployed q) (e.completed verify) ≤
      (2 : ℝ)^(-(lam - 560/1000)) + e.api.streamAdvantage read q (e.completed verify) :=
  e.deployed_on_calls (Or.inr rfl) hX hc read q hq h verify lam hlam hideal

/-- Each hybrid step changes one signing call with all its attempts. -/
theorem deployed_single_on_calls (hn : n = 512 ∨ n = 1024) (hX : XofStreams g.X) (hc : ClearOk)
    (read : g.api.Reader) (q : ℕ) (hq : q ≤ 2^64) (h : g.api.OnCalls read q)
    (verify : Verifier) (lam : ℝ) (hlam : lam ∈ Set.Icc 0 (lamTable n))
    (hideal : prob (g.api.reference q) (g.forges verify) ≤ (2 : ℝ)^(-lam)) :
    prob (g.api.deployed q) (g.completed verify) ≤ (2 : ℝ)^(-(lam - lossLimit n)) +
      ∑ j ∈ Finset.range q, g.api.singleAdvantage read q j (g.completed verify) :=
  (g.deployed_on_calls hn hX hc read q hq h verify lam hlam hideal).trans
    (add_le_add le_rfl (g.api.streamAdvantage_le_sum read q _))

end FalconQ64.Refine.FullRust.Forgery.Game
