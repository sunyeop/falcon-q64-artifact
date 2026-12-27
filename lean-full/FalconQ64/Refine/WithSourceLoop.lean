/-
Checked iteration from the actual translated sample results. Each next
buffer and the Aeneas borrow-back function come from that iteration.
The last attempt is run even when the checked increment rejects the call.
-/
import FalconQ64.Refine.WithSourceOutput
import FalconQ64.Refine.FullRustReturn

set_option autoImplicit false

namespace FalconQ64.Refine.WithSource

open Aeneas Aeneas.Std Result falcon_scalar
open FalconQ64.Spec FalconQ64.Spec.Output FalconQ64.Spec.SignLoop
open DirectOutput (BackT BufOK bufferViews finalResult u64_checked_succ codeOutcome_true_ne_retry
  codeOutcome ivals)
open FalconQ64.Spec.DirectSigner (callResults)
open FullRust (CorrectReturn)

/-- The local premise concerns a single attempt, at the supplied counter,
for any incoming buffers of the size required by the implementation. -/
def StepAt (src : Source) (key : signing.SigningKey) (t : Storage.ExpandedKey)
    (mu : Std.Array Std.U8 64#usize) (hedged : Std.Array Std.U8 40#usize)
    (i : ℕ) (o : CandidateOutcome) : Prop :=
  ∀ a : Std.U64, a.val = i → ∀ b, BufOK t.n b →
    CorrectReturn t.n t.logn o (sample_attempt src key mu hedged a b)

theorem loop_run (src : Source) (key : signing.SigningKey) (t : Storage.ExpandedKey)
    (mu : Std.Array Std.U8 64#usize) (hedged : Std.Array Std.U8 40#usize)
    (o : CandidateOutcome) (expected : Option (List ℕ)) (back0 : BackT) :
    ∀ (m : ℕ) (back : BackT) (b : signing.AttemptBuffers) (a : Std.U64),
      (∀ x, back x = back0 x) → BufOK t.n b → a.val + m + 1 ≤ 2 ^ 64 →
      (a.val + m + 1 < 2 ^ 64 → o ≠ .retry ∧ callResults [o] = [expected]) →
      (a.val + m + 1 = 2 ^ 64 → expected = none) →
      (∀ k ≤ m, StepAt src key t mu hedged (a.val + k) (if k < m then .retry else o)) →
      (attempt_loop_loop src back key.degree key.logn key.h key.f key.big_f key.root key.leaves
        key.nodes key.hashed_public key.hashed_fg mu hedged b a ⦃ res =>
        (∀ x, res.2.2 x = back0 x) ∧ BufOK t.n res.2.1 ∧
        (res.1 = true → finalResult t.logn res.2.1 = expected) ∧ (res.1 = false → expected = none) ⦄) ∧
      RetryCount src key mu hedged back b a m := by
  intro m
  induction m with
  | zero =>
    intro back b a hback hb hlt hstop hlim hk
    have h0 := hk 0 le_rfl a rfl b hb
    rw [ite_eq_right (Nat.lt_irrefl 0)] at h0
    obtain ⟨⟨r, b', sab⟩, hsa, hb', hsab, hout⟩ := h0
    change ∀ x, sab x = x at hsab
    change codeOutcome t.logn (Spec.DirectSigner.bytesOf b'.salt.val) r (ivals b'.z1) = _ at hout
    have hsa' : sample_attempt src
        { degree := key.degree, logn := key.logn, h := key.h, f := key.f, big_f := key.big_f,
          root := key.root, leaves := key.leaves, nodes := key.nodes,
          hashed_public := key.hashed_public, hashed_fg := key.hashed_fg } mu hedged a b =
        ok (r, b', sab) := hsa
    by_cases hmax : a.val + 1 = 2 ^ 64
    · have hlim' := hlim (by omega)
      have hbody := attempt_at_limit src key mu hedged a hmax b b' back r sab hsa
      unfold attempt_loop_loop
      rw [FalconQ64.Refine.StreamAux.loop_done _ _ _ hbody, WP.spec_ok]
      refine ⟨?_, RetryCount.done hbody⟩
      exact ⟨fun x => by simp only [hsab, hback], hb', (fun h => by cases h), fun _ => hlim'⟩
    obtain ⟨ho, hexp⟩ := hstop (by omega)
    obtain ⟨a1, ha1, -⟩ := u64_checked_succ a (by omega)
    unfold attempt_loop_loop
    cases r with
    | none =>
      have hbody : body src key.degree key.logn key.h key.f key.big_f key.root
          key.leaves key.nodes key.hashed_public key.hashed_fg mu hedged back b a =
          ok (.done (false, b', fun ab => back (sab ab))) := by
        unfold body
        rw [hsa']
        simp only [bind_ok]
        rfl
      rw [FalconQ64.Refine.StreamAux.loop_done _ _ _ hbody, WP.spec_ok]
      refine ⟨?_, RetryCount.done hbody⟩
      refine ⟨fun x => by simp only [hsab, hback], hb', (fun h => by cases h), fun _ => ?_⟩
      have : o = .arithmeticFailure := hout.symm
      subst this
      simpa [callResults] using hexp.symm
    | some acc =>
      cases acc with
      | false => exact absurd hout.symm ho
      | true =>
        have hbody : body src key.degree key.logn key.h key.f key.big_f key.root
            key.leaves key.nodes key.hashed_public key.hashed_fg mu hedged back b a =
            ok (.done (true, b', fun ab => back (sab ab))) := by
          unfold body
          rw [hsa']
          simp only [bind_ok, lift, ha1]
          rfl
        rw [FalconQ64.Refine.StreamAux.loop_done _ _ _ hbody, WP.spec_ok]
        refine ⟨?_, RetryCount.done hbody⟩
        refine ⟨fun x => by simp only [hsab, hback], hb', fun _ => ?_, fun h => by cases h⟩
        simp only [finalResult]
        rw [hout]
        cases o with
        | retry => exact absurd rfl ho
        | accept sig => simpa [callResults] using hexp
        | arithmeticFailure => simpa [callResults] using hexp
  | succ m ih =>
    intro back b a hback hb hlt hstop hlim hk
    have h0 := hk 0 (Nat.zero_le _) a rfl b hb
    rw [ite_eq_left (Nat.zero_lt_succ m)] at h0
    obtain ⟨⟨r, b', sab⟩, hsa, hb', hsab, hout⟩ := h0
    change ∀ x, sab x = x at hsab
    change codeOutcome t.logn (Spec.DirectSigner.bytesOf b'.salt.val) r (ivals b'.z1) = _ at hout
    have hsa' : sample_attempt src
        { degree := key.degree, logn := key.logn, h := key.h, f := key.f, big_f := key.big_f,
          root := key.root, leaves := key.leaves, nodes := key.nodes,
          hashed_public := key.hashed_public, hashed_fg := key.hashed_fg } mu hedged a b =
        ok (r, b', sab) := hsa
    obtain ⟨a1, ha1, ha1v⟩ := u64_checked_succ a (by omega)
    cases r with
    | none => cases hout
    | some acc =>
      cases acc with
      | true => exact absurd hout (codeOutcome_true_ne_retry _ _ _)
      | false =>
        have hbody : body src key.degree key.logn key.h key.f key.big_f key.root
            key.leaves key.nodes key.hashed_public key.hashed_fg mu hedged back b a =
            ok (.cont (fun ab => back (sab ab), b', a1)) := by
          unfold body
          rw [hsa']
          simp only [bind_ok, lift, ha1]
          rfl
        unfold attempt_loop_loop
        rw [FalconQ64.Refine.StreamAux.loop_cont _ _ _ hbody]
        refine And.imp (fun h => h) (RetryCount.cont hbody) (ih (fun ab => back (sab ab)) b' a1
          (fun x => by simp only [hsab, hback]) hb'
          (by rw [ha1v]; omega) (fun h => hstop (by rw [ha1v] at h; omega))
          (fun h => hlim (by rw [ha1v] at h; omega)) (fun k hkm => ?_))
        rw [ha1v, show a.val + 1 + k = a.val + (k + 1) by omega]
        simpa only [Nat.succ_lt_succ_iff] using hk (k+1) (by omega)

theorem loop_spec (src : Source) (key : signing.SigningKey) (t : Storage.ExpandedKey)
    (mu : Std.Array Std.U8 64#usize) (hedged : Std.Array Std.U8 40#usize)
    (o : CandidateOutcome) (expected : Option (List ℕ))
    (m : ℕ) (hm : m + 1 ≤ 2 ^ 64)
    (hstop : m + 1 < 2 ^ 64 → o ≠ .retry ∧ callResults [o] = [expected])
    (hlim : m + 1 = 2 ^ 64 → expected = none)
    (hk : ∀ k ≤ m, StepAt src key t mu hedged k (if k < m then .retry else o))
    (b : signing.AttemptBuffers) (hb : BufOK t.n b) :
    (attempt_loop src key mu hedged 0#u64 b ⦃ res =>
      (∀ x, res.2.2 x = x) ∧ BufOK t.n res.2.1 ∧
      (res.1 = true → finalResult t.logn res.2.1 = expected) ∧ (res.1 = false → expected = none) ⦄) ∧
    RetryCount src key mu hedged bufferViews b 0#u64 m := by
  have hr := loop_run src key t mu hedged o expected bufferViews m bufferViews b 0#u64 (fun _ => rfl) hb
    (by simpa using hm) (by simpa using hstop) (by simpa using hlim)
    (fun k hkm => by simpa using hk k hkm)
  refine ⟨?_, hr.2⟩
  unfold attempt_loop
  apply WP.spec_bind hr.1
  rintro ⟨acc, b2, back⟩ ⟨hback, hb2, h1, h2⟩
  show WP.spec (ok _) _
  rw [WP.spec_ok]
  refine ⟨fun x => ?_, hb2, h1, h2⟩
  have hbx : back x = (x.salt, x.z0, x.z1, x.target, x.cf, x.ncf, x.scratch, x.words) := hback x
  simp only [hbx]

end FalconQ64.Refine.WithSource
