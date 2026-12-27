/-
Accounting for public calls and actual extracted sample_attempt labels.
A bound on the number of queries is not a bound of the same size on the
number of attempts. These deterministic identities are independent of
the probabilistic comparison window used in Theorem 5.
-/
import FalconQ64.Refine.CheckedSource
import FalconQ64.Refine.CheckedSamples

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust.Public

open Aeneas Aeneas.Std Result falcon_scalar
open FalconQ64.Spec.PathDist
open FalconQ64.Math.FullQueryProcess (feedback)
open FalconQ64.Refine.RustQueries (Reply)

variable {Ω : Type} {n : ℕ} (p : Public Ω n)

/-- Each completed reply, including a failure, took one more attempt
than its publicly reported retry count. -/
def attempts (ys : List Reply) : ℕ := (ys.map (fun r => r.2 + 1)).sum

structure Accounting (q : ℕ) (ys : List Reply) : Prop where
  calls : ys.length ≤ q
  counts : ∀ y ∈ ys, y.2 < 2^64

theorem attempts_eq (ys : List Reply) :
    attempts ys = (ys.map Prod.snd).sum + ys.length := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    change y.2 + 1 + attempts ys = _
    rw [ih, List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem Accounting.attempts_le {q : ℕ} {ys : List Reply} (h : Accounting q ys) :
    attempts ys ≤ ys.length * 2^64 := by
  have hc := h.counts
  clear h
  induction ys with
  | nil => simp [attempts]
  | cons y ys ih =>
    have ht := ih (fun z hz => hc z (List.mem_cons_of_mem _ hz))
    have hy := hc y List.mem_cons_self
    change y.2 + 1 + attempts ys ≤ _
    rw [List.length_cons, Nat.succ_mul]
    omega

theorem Accounting.full_bound {q : ℕ} {ys : List Reply} (h : Accounting q ys) (hq : q ≤ 2^64) :
    ys.length ≤ attempts ys ∧ attempts ys ≤ q * 2^64 ∧ attempts ys ≤ 2^128 := by
  have hu := h.attempts_le.trans (Nat.mul_le_mul_right _ h.calls)
  refine ⟨?_, hu, hu.trans ((Nat.mul_le_mul_right _ hq).trans_eq ?_)⟩
  · rw [attempts_eq]
    exact Nat.le_add_left _ _
  · rw [← pow_add]

/-- Replay of the public requests. The j-th completed call uses the
j-th row even if its previous calls needed many attempts. -/
def Called (service : Service) (ω : Ω) (obs : List Reply)
    (rows : List (List (List ℕ))) (ys : List Reply) : Prop :=
  ∀ pre y post, ys = pre ++ y :: post →
    p.stop ω (obs ++ pre) = false ∧
    ∃ row, rows[pre.length]? = some row ∧ p.serviceCall service ω (obs ++ pre) row = some y

theorem feedback_calls (service : Service) (ω : Ω) (obs : List Reply)
    (rows : List (List (List ℕ))) (ys : List Reply)
    (h : feedback (p.serviceCall service ω) (p.stop ω) obs rows = some ys) :
    ∃ tail, ys = obs ++ tail ∧ Accounting rows.length tail ∧
      p.Called service ω obs rows tail := by
  induction rows generalizing obs with
  | nil =>
    have he : obs = ys := Option.some.inj h
    exact ⟨[], by simp [he], ⟨le_rfl, by simp⟩, by simp [Called]⟩
  | cons row rows ih =>
    rw [feedback] at h
    cases hs : p.stop ω obs with
    | true =>
      rw [ite_eq_left hs] at h
      have he := Option.some.inj h
      exact ⟨[], by simp [he], ⟨Nat.zero_le _, by simp⟩, by simp [Called]⟩
    | false =>
      simp only [hs, Bool.false_eq_true, ite_false] at h
      cases hr : p.serviceCall service ω obs row with
      | none => rw [hr] at h; cases h
      | some y =>
        rw [hr] at h
        obtain ⟨tail, hy, ha, hcalled⟩ := ih (obs ++ [y]) h
        refine ⟨y :: tail, by simpa only [List.append_assoc, List.singleton_append] using hy,
          ⟨Nat.succ_le_succ ha.calls, ?_⟩, ?_⟩
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact WithSource.count_bound hr
          · exact ha.counts z hz
        · intro pre z post he
          cases pre with
          | nil =>
            obtain ⟨rfl, rfl⟩ := List.cons.inj he
            rw [List.append_nil]
            exact ⟨hs, row, rfl, hr⟩
          | cons x pre =>
            obtain ⟨rfl, ht⟩ := List.cons.inj he
            have hc := hcalled pre z post ht
            simpa only [List.append_assoc, List.singleton_append, List.length_cons,
              List.getElem?_cons_succ] using hc

theorem service_accounting (service : Service) (q : ℕ) (ω : Ω) (ys : List Reply)
    (h : some (ω, ys) ∈ ((p.experiment.environments q).map (p.serviceRun service)).support) :
    Accounting q ys ∧ ∃ rows : List (List (List ℕ)), rows.length = q ∧ p.Called service ω [] rows ys := by
  rw [PMF.support_map] at h
  obtain ⟨x, hx, he⟩ := h
  rw [Experiment.environments, Spec.PathDist.experiment, PMF.support_bind] at hx
  obtain ⟨u, _, hx⟩ := Set.mem_iUnion₂.mp hx
  rw [PMF.support_map] at hx
  obtain ⟨rows, hr, rfl⟩ := hx
  have hl := seqDist_length _ _ _ _ hr
  obtain ⟨zs, hz, he⟩ := Option.map_eq_some_iff.mp he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  obtain ⟨tail, ht, ha, hc⟩ := p.feedback_calls service _ _ _ _ hz
  rw [List.nil_append] at ht
  subst tail
  exact ⟨hl ▸ ha, rows, hl, hc⟩

/-- This applies to the fresh-stream public API without any success
hypothesis about individual hash or sampling operations. -/
theorem queries_accounting (read : p.Reader) (q : ℕ) (ω : Ω) (ys : List Reply)
    (h : some (ω, ys) ∈ (p.queries read q).support) : Accounting q ys :=
  (p.service_accounting (p.freshService read) q ω ys h).1

/-- Every reply from the deterministic signer is a measured operational
reply to the precise request made after its prefix. -/
theorem deployed_calls (q : ℕ) (ω : Ω) (ys : List Reply)
    (h : some (ω, ys) ∈ (p.deployed q).support) :
    Accounting q ys ∧ ∀ pre y post, ys = pre ++ y :: post →
      p.stop ω pre = false ∧ CheckedOutput.Operational (p.input ω).raw (p.ask ω pre) y := by
  rw [← p.original_law q] at h
  obtain ⟨ha, rows, _, hc⟩ := p.service_accounting originalService q ω ys h
  refine ⟨ha, ?_⟩
  intro pre y post he
  obtain ⟨hs, row, _, hr⟩ := hc pre y post he
  rw [List.nil_append] at hs hr
  refine ⟨hs, CheckedOutput.execute_eq_some.mp ?_⟩
  rw [← p.observe_original ω pre]
  exact hr

/-- Replaying exactly the same context, message and 40-byte seed on the
same key also repeats the disclosed count. The original program gives
no independence guarantee for those two calls. -/
theorem deployed_repeated (q : ℕ) (ω : Ω) (ys : List Reply)
    (h : some (ω, ys) ∈ (p.deployed q).support) (pre pre' : List Reply)
    (y y' : Reply) (post post' : List Reply)
    (hy : ys = pre ++ y :: post) (hy' : ys = pre' ++ y' :: post')
    (he : p.ask ω pre = p.ask ω pre') : y = y' := by
  have hr := (p.deployed_calls q ω ys h).2
  have ha := (hr pre y post hy).2
  rw [he] at ha
  exact ha.unique (hr pre' y' post' hy').2

/-- The absolute counter budget for completed adaptive interactions.
This is independent of any probabilistic estimate on long retry runs. -/
theorem deployed_budget (q : ℕ) (hq : q ≤ 2^64) (ω : Ω) (ys : List Reply)
    (h : some (ω, ys) ∈ (p.deployed q).support) :
    ys.length ≤ q ∧ ys.length ≤ attempts ys ∧ attempts ys ≤ q * 2^64 ∧ attempts ys ≤ 2^128 := by
  have ha := (p.deployed_calls q ω ys h).1
  exact ⟨ha.calls, ha.full_bound hq⟩

theorem queries_budget (read : p.Reader) (q : ℕ) (hq : q ≤ 2^64) (ω : Ω) (ys : List Reply)
    (h : some (ω, ys) ∈ (p.queries read q).support) :
    ys.length ≤ q ∧ ys.length ≤ attempts ys ∧ attempts ys ≤ q * 2^64 ∧ attempts ys ≤ 2^128 := by
  have ha := p.queries_accounting read q ω ys h
  exact ⟨ha.calls, ha.full_bound hq⟩

/-- All u64-labeled samples used in one of the completed queries exist
in the original extraction, including its terminal attempt. -/
theorem deployed_samples (q : ℕ) (ω : Ω) (ys : List Reply)
    (h : some (ω, ys) ∈ (p.deployed q).support)
    (pre : List Reply) (y : Reply) (post : List Reply) (hy : ys = pre ++ y :: post) :
    let a := p.ask ω pre
    ∃ v key mu he,
      preparation.prepare_key_q64 (p.input ω).raw = ok (some v) ∧
      signing.SigningKey.from_prepared v.slice = ok (some key) ∧
      hashRequest key a.raw = ok mu ∧ CheckedOutput.hedge key a mu = ok he ∧
      ∀ i ≤ y.2, ∃ u : Std.U64, ∃ d r c sab, u.val = i ∧
        signing.sample_attempt key mu he u d = ok (r, c, sab) ∧
        (i < y.2 → r = some false) ∧ (i = y.2 → r = some false → u.val + 1 = 2^64) := by
  intro a
  obtain ⟨v, key, mu, he, _, hv, hk, hm, hh, count, _, _⟩ :=
    ((p.deployed_calls q ω ys h).2 pre y post hy).2
  refine ⟨v, key, mu, he, hv, hk, hm, hh, ?_⟩
  intro i hi
  obtain ⟨u, d, r, c, sab, hu, ht⟩ := count.sample_at i hi
  change u.val = 0 + i at hu
  exact ⟨u, d, r, c, sab, by simpa using hu, ht⟩

end FalconQ64.Refine.FullRust.Public
