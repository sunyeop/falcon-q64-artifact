/-
The two public Rust signing wrappers above the checked attempt loop.
Only the extracted declarations are used here. The conditional theorem
about `sign_in_domain` is discharged in `CheckedOutput`.
-/
import FalconQ64.Refine.Storage

set_option autoImplicit false

namespace FalconQ64.Refine.SignEntry

open Aeneas Aeneas.Std Result falcon_scalar

/-- The domain literal in the two public signing entry points, "FNDSAZAC". -/
def domain : Std.Array Std.U8 8#usize :=
  Std.Array.make 8#usize [70#u8, 78#u8, 68#u8, 83#u8, 65#u8, 90#u8, 65#u8, 67#u8]

theorem domain_bytes :
    domain.val.map (·.val) = [70, 78, 68, 83, 65, 90, 65, 67] := rfl

theorem sign_into_eq (key : signing.SigningKey) (ctx msg : Slice Std.U8)
    (seed : Std.Array Std.U8 40#usize) (out : Slice Std.U8) (work : signing.SignWorkspace) :
    signing.SigningKey.sign_into key ctx msg seed out work =
      signing.SigningKey.sign_in_domain key ctx msg (Std.Array.to_slice seed) domain 0#u64 out work :=
  by simp only [signing.SigningKey.sign_into, lift, bind_ok, domain]

theorem sign_prepared_eq (bytes ctx msg : Slice Std.U8) (seed : Std.Array Std.U8 40#usize)
    (key : signing.SigningKey) (hk : signing.SigningKey.from_prepared bytes = ok (some key)) :
    signing.sign_prepared bytes ctx msg seed = signing.SigningKey.sign key ctx msg seed := by
  unfold signing.sign_prepared
  rw [hk]
  simp only [bind_ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch]

/-- Both degrees allocate a workspace with the lengths tested at sign time. -/
theorem workspace_new (logn : Std.Usize) (hlog : logn.val = 9 ∨ logn.val = 10) :
    ∃ work, signing.SignWorkspace.new logn = ok (some work) ∧
      work.words.val.length = 2 * 2 ^ logn.val ∧
      work.coefficients.val.length = 6 * 2 ^ logn.val := by
  have hs : signing.SignWorkspace.new logn ⦃ r => ∃ work, r = some work ∧
      work.words.val.length = 2 * 2 ^ logn.val ∧
      work.coefficients.val.length = 6 * 2 ^ logn.val ⦄ := by
    have hn : 2 ^ logn.val ≤ 1024 := by rcases hlog with h | h <;> rw [h] <;> norm_num
    unfold signing.SignWorkspace.new
    split_ifs with h9 h10
    · rcases hlog with h | h
      · exact False.elim ((bne_iff_ne.mp h9) (UScalar.eq_of_val_eq (by rw [h]; rfl)))
      · exact False.elim ((bne_iff_ne.mp h10) (UScalar.eq_of_val_eq (by rw [h]; rfl)))
    all_goals
      step with FalconQ64.Refine.sto_shl_one_usize logn (by omega) as ⟨n, hn'⟩
      have hnb : n.val ≤ 1024 := by rw [hn']; exact hn
      simp only [signing.fixed.TreeWord.Insts.CoreDefaultDefault.default, bind_ok]
      step as ⟨i, hi⟩
      step with alloc.vec.from_elem_spec signing.fixed.TreeWord.Insts.CoreCloneClone _ _ rfl as ⟨v, hv, hvl⟩
      step as ⟨i', hi'⟩
      step with alloc.vec.from_elem_spec core.clone.CloneI16 _ _ rfl as ⟨v', hv', hvl'⟩
      refine ⟨_, rfl, ?_, ?_⟩
      · show v.length = 2 * 2 ^ logn.val
        rw [hvl, hi, hn']
      · show v'.length = 6 * 2 ^ logn.val
        rw [hvl', hi', hn']
  obtain ⟨_, hw, w, rfl, hww, hwc⟩ := FalconQ64.Refine.exists_ok_of_spec hs
  exact ⟨w, hw, hww, hwc⟩

theorem checked_add_at_limit (a : Std.U64) (ha : a.val + 1 = 2 ^ 64) :
    U64.checked_add a 1#u64 = none := by
  have hs := U64.checked_add_bv_spec a 1#u64
  rcases hc : U64.checked_add a 1#u64 with _ | z
  · rfl
  · rw [hc] at hs
    have hle := hs.1
    simp [U64.max_eq] at hle
    omega

/-- The final counter value forces a failed call for every candidate,
including a Boolean acceptance. The sample's buffer updates and backward
function are preserved. -/
theorem attempt_at_limit (key : signing.SigningKey)
    (mu : Std.Array Std.U8 64#usize) (hedged : Std.Array Std.U8 40#usize)
    (a : Std.U64) (ha : a.val + 1 = 2 ^ 64) (b b' : signing.AttemptBuffers)
    (back : signing.AttemptBuffers → (Slice Std.U8 × Slice Std.I16 × Slice Std.I16 ×
      Slice Std.I16 × Slice Std.I16 × Slice Std.I16 × Slice Std.I16 × Slice signing.fixed.TreeWord))
    (r : Option Bool) (sab : signing.AttemptBuffers → signing.AttemptBuffers)
    (hsa : signing.sample_attempt key mu hedged a b = ok (r, b', sab)) :
    signing.attempt_loop_loop.body key.degree key.logn key.h key.f key.big_f key.root
      key.leaves key.nodes key.hashed_public key.hashed_fg mu hedged back b a =
      ok (.done (false, b', fun ab => back (sab ab))) := by
  have hn := checked_add_at_limit a ha
  cases key
  unfold signing.attempt_loop_loop.body
  dsimp only
  rw [hsa]
  cases r <;> simp only [bind_ok, lift, hn] <;> rfl

/-- Passing a workspace and output buffer freshly allocated by `sign`
to the verified `sign_into` also yields the verified byte vector. -/
theorem sign_of_sign_into (key : signing.SigningKey) (ctx msg : Slice Std.U8)
    (seed : Std.Array Std.U8 40#usize) (len : Std.Usize)
    (hl : key.logn.val = 9 ∨ key.logn.val = 10)
    (hlen : signing.signature_len key.logn = ok (some len)) (expected : Option (List ℕ))
    (hcall : ∀ (out : Slice Std.U8) (w : signing.SignWorkspace),
      out.length = len.val →
      w.words.val.length = 2 * 2 ^ key.logn.val →
      w.coefficients.val.length = 6 * 2 ^ key.logn.val →
      ∃ r out' w', signing.SigningKey.sign_into key ctx msg seed out w = ok (r, out', w') ∧
        r.map (fun _ => out'.val.map (·.val)) = expected) :
    ∃ v, signing.SigningKey.sign key ctx msg seed = ok v ∧
      v.map (fun b => b.val.map (·.val)) = expected := by
  obtain ⟨work, hw, hww, hwc⟩ := workspace_new key.logn hl
  obtain ⟨v, hv, -, hvlen⟩ := FalconQ64.Refine.exists_ok_of_spec
    (alloc.vec.from_elem_spec core.clone.CloneU8 0#u8 len rfl)
  obtain ⟨r, out', work', hc, hr⟩ := hcall v.slice work hvlen hww hwc
  unfold signing.SigningKey.sign
  rw [hw]
  simp only [bind_ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch, hlen, hv]
  have hd : lift (alloc.vec.Vec.deref_mut v) =
      ok (v.slice, fun s => ({ slice := s } : alloc.vec.Vec Std.U8)) := rfl
  rw [hd, bind_ok]
  change ∃ res, (do
    let (o2, s1, _) ← signing.SigningKey.sign_into key ctx msg seed v.slice work
    let cf2 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o2
    match cf2 with
    | core.ops.control_flow.ControlFlow.Continue _ => ok (some ({ slice := s1 } : alloc.vec.Vec Std.U8))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
        (alloc.vec.Vec Std.U8) residual) = ok res ∧ res.map (fun b => b.val.map (·.val)) = expected
  simp only [hc, bind_ok]
  change ∃ res, (do
    let cf2 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch r
    match cf2 with
    | core.ops.control_flow.ControlFlow.Continue _ => ok (some ({ slice := out' } : alloc.vec.Vec Std.U8))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
        (alloc.vec.Vec Std.U8) residual) = ok res ∧ res.map (fun b => b.val.map (·.val)) = expected
  cases r with
  | none =>
    refine ⟨none, ?_, hr⟩
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
  | some b =>
    refine ⟨some ⟨out'⟩, ?_, hr⟩
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok]

end FalconQ64.Refine.SignEntry
