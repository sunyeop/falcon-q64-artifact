/-
Propagation of an actual arithmetic error through the translated public
signing wrappers. The source parameter affects only stream initialization.
An error bypasses the ordinary return branches, including checked rejection
and the optional signature encoding.
-/
import FalconQ64.Refine.WithSourceExecution

set_option autoImplicit false

namespace FalconQ64.Refine.WithSource

open Aeneas Aeneas.Std Result falcon_scalar
open FalconQ64.Spec
open FalconQ64.Spec.DirectSigner (XofStreams bytesOf)
open RustForgery (PreparedKey)
open CheckedOutput (Request)

private theorem split_prefix {α : Type} (s : Slice α) (n : Std.Usize)
    (h : n.val ≤ s.length) :
    ∃ a b back, core.slice.Slice.split_at_mut s n = ok ((a, b), back) ∧
      a.length = n.val ∧ b.length = s.length - n.val := by
  obtain ⟨⟨⟨a, b⟩, back⟩, he, ha, hb, _⟩ :=
    exists_ok_of_spec (core.slice.Slice.split_at_mut.spec s n h)
  exact ⟨a, b, back, he, ha, hb⟩

/-- The successful split prefix in `sign_buffers` produces exactly the
buffer sizes required by the attempt loop. On error there is no encoding. -/
private theorem buffers_failure (src : Source) (key : signing.SigningKey)
    (t : Storage.ExpandedKey) (hv : Spec.DirectSigner.KeyView key t) (hin : Storage.InRange t)
    (mu : Std.Array Std.U8 64#usize) (he : Std.Array Std.U8 40#usize)
    (sig : Slice Std.U8) (coeff : Slice Std.I16) (words : Slice signing.fixed.TreeWord)
    (hsl : sig.length = Output.sigLength (Storage.degreeOf t.logn))
    (hcl : coeff.length = 6 * t.n) (hwl : words.length = 2 * t.n)
    (hloop : ∀ b, DirectOutput.BufOK t.n b →
      attempt_loop src key mu he 0#u64 b = fail .integerOverflow) :
    sign_buffers src key mu he 0#u64 sig coeff words = fail .integerOverflow := by
  have hlen : 41 ≤ sig.length := by
    rw [hsl, (DirectOutput.sigLength_val t hin).1]
    exact Nat.le_add_right _ _
  obtain ⟨nn, hnn, hnv⟩ := exists_ok_of_spec
    (sto_shl_one_usize key.logn (by rw [hv.1]; have := hin.1; omega))
  have hn : nn.val = t.n := by rw [hnv, hv.1]; rfl
  obtain ⟨_, tail, _, e₀, _, htail⟩ := split_prefix sig 1#usize (by simpa using
    (show 1 ≤ sig.length by omega))
  obtain ⟨salt, _, _, e₁, hsalt, _⟩ := split_prefix tail 40#usize (by
    simp only [htail]; change 40 ≤ sig.length - 1; omega)
  obtain ⟨z0, r1, _, e₂, hz0, h1⟩ := split_prefix coeff nn (by omega)
  obtain ⟨z1, r2, _, e₃, hz1, h2⟩ := split_prefix r1 nn (by omega)
  obtain ⟨target, r3, _, e₄, ht, h3⟩ := split_prefix r2 nn (by omega)
  obtain ⟨cf, r4, _, e₅, hc, h4⟩ := split_prefix r3 nn (by omega)
  obtain ⟨ncf, scratch, _, e₆, hnc, h5⟩ := split_prefix r4 nn (by omega)
  have hb : DirectOutput.BufOK t.n
      { salt, z0, z1, target, cf, ncf, scratch, words } := by
    exact ⟨hsalt, hz0.trans hn, hz1.trans hn, ht.trans hn, hc.trans hn,
      hnc.trans hn, by change scratch.length = t.n; omega, hwl⟩
  unfold sign_buffers
  simp only [hnn, e₀, e₁, e₂, e₃, e₄, e₅, e₆, bind_ok, uncurry_apply_pair,
    hloop _ hb, bind_fail]

/-- Expose the two primitive calls of a digest whose value was already
established by `hashRequest_spec` or `hedge_spec`. -/
private theorem digest_run (X : List ℕ → ℕ → ℕ) (hX : XofStreams X)
    (parts : Slice (Slice Std.U8)) {m : Std.Usize} (value : Std.Array Std.U8 m)
    (h : (do
      let sr ← signing.xof parts
      let buf := Array.repeat m 0#u8
      let (_, s) ← shake.Shake256Reader.read sr buf.to_slice
      ok (buf.from_slice s)) = ok value) :
    ∃ sr sr' s, signing.xof parts = ok sr ∧
      shake.Shake256Reader.read sr (Array.repeat m 0#u8).to_slice = ok (sr', s) ∧
      (Array.repeat m 0#u8).from_slice s = value := by
  obtain ⟨sr, hx, hs⟩ := hX parts
  obtain ⟨sr', s, hr, _⟩ := hs 1 (Array.repeat m 0#u8).to_slice
  simp only [hx, bind_ok, hr] at h
  exact ⟨sr, sr', s, hx, hr, Result.ok_injective h⟩

variable {n : ℕ}

private theorem domain_failure (src : Source) (key : PreparedKey n)
    (X : List ℕ → ℕ → ℕ) (hX : XofStreams X) (a : Request) (len : Std.Usize)
    (hlen : signing.signature_len key.runtimeKey.logn = ok (some len))
    (hval : len.val = Output.sigLength (Storage.degreeOf key.mathKey.t.logn))
    (out : Slice Std.U8) (work : signing.SignWorkspace)
    (hout : out.length = len.val) (hww : work.words.val.length = 2 * key.mathKey.t.n)
    (hwc : work.coefficients.val.length = 6 * key.mathKey.t.n)
    (hloop : ∀ (mu : Std.Array Std.U8 64#usize) (he : Std.Array Std.U8 40#usize),
      bytesOf mu.val = (a.input key.mathKey.t).mu X →
      bytesOf he.val = (a.input key.mathKey.t).hedged X →
      ∀ b, DirectOutput.BufOK key.mathKey.t.n b →
        attempt_loop src key.runtimeKey mu he 0#u64 b = fail .integerOverflow) :
    sign_in_domain src key.runtimeKey a.ctx a.msg a.seed.to_slice SignEntry.domain
      0#u64 out work = fail .integerOverflow := by
  have hin := key.mathKey.setup.guarantee.in_range
  have hl := key.view.1
  have hn := DirectOutput.inRange_n _ hin
  obtain ⟨nn, hnn, hnv⟩ := exists_ok_of_spec
    (sto_shl_one_usize key.runtimeKey.logn (by rw [hl]; have := hin.1; omega))
  have hnnv : nn.val = key.mathKey.t.n := by rw [hnv, hl]; rfl
  have hm : 2 ^ 32 - 1 ≤ Usize.max := by
    rcases System.Platform.numBits_eq with h | h <;> simp [Usize.max, Usize.numBits, h]
  obtain ⟨i2, he2, hi2⟩ := exists_ok_of_spec
    (UScalar.mul_spec (x := 2#usize) (y := nn) (by
      simp [UScalar.max_USize_eq]; omega))
  obtain ⟨i4, he4, hi4⟩ := exists_ok_of_spec
    (UScalar.mul_spec (x := 6#usize) (y := nn) (by
      simp [UScalar.max_USize_eq]; omega))
  have c1 : ¬ (Slice.len out < len) := by
    intro h; have : (Slice.len out).val < len.val := h; rw [Slice.len_val, hout] at this; omega
  have c2 : ¬ ((alloc.vec.Vec.len work.words != i2) = true) := by
    rw [bne_iff_ne, not_not]; apply UScalar.eq_of_val_eq
    rw [hi2, hnnv]; simpa [alloc.vec.Vec.len] using hww
  have c3 : ¬ ((alloc.vec.Vec.len work.coefficients != i4) = true) := by
    rw [bne_iff_ne, not_not]; apply UScalar.eq_of_val_eq
    rw [hi4, hnnv]; simpa [alloc.vec.Vec.len] using hwc
  have c4 : ¬ (Slice.len a.ctx > 255#usize) := by
    intro h; have : 255 < (Slice.len a.ctx).val := h
    rw [Slice.len_val] at this; exact (Nat.not_lt_of_ge this) a.valid
  obtain ⟨hmu, hmub⟩ := FullRust.hashRequest_spec X hX _ _ key.view a.raw SignEntry.domain
  obtain ⟨he, hhe, hheb⟩ := CheckedOutput.hedge_spec key X hX a _ hmub
  obtain ⟨_, _, _, hx₀, hr₀, hm₀⟩ := digest_run X hX (FullRust.hashParts key.runtimeKey a.raw) _ hmu
  obtain ⟨_, _, _, hx₁, hr₁, hm₁⟩ :=
    digest_run X hX (CheckedOutput.hedgeParts key.runtimeKey a _) _ hhe
  obtain ⟨⟨s, _⟩, hind, _, hsl, _⟩ := exists_ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
      ⟨len⟩ out (by exact hout.ge))
  have hbuf := buffers_failure src _ _ key.view hin _ he s work.coefficients.slice work.words.slice
    (hsl.trans hval) hwc hww (hloop _ he hmub hheb)
  simp only [FullRust.hashParts, CheckedOutput.Request.raw] at hx₀
  simp only [CheckedOutput.hedgeParts] at hx₁
  unfold sign_in_domain
  simp only [hnn, hlen, bind_ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    ite_eq_right c1, he2, ite_eq_right c2, he4, ite_eq_right c3, ite_eq_right c4]
  simp only [lift, core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeFullSlice, core.slice.index.SliceIndexRangeFullSlice.index,
    bind_ok, Array.to_slice_mut, uncurry_apply_pair, hx₀, hr₀, hm₀, hx₁, hr₁, hm₁]
  simp only [core.slice.index.Slice.index_mut, uncurry_apply_pair,
    hind, alloc.vec.Vec.deref_mut, bind_ok, hbuf, bind_fail]

/-- A failing attempt loop propagates its error through the public signing
entry point. Its inputs are the actual message digest, hedge and allocated
buffers, with counter zero. -/
theorem sign_prepared_failure (src : Source) (key : PreparedKey n)
    (X : List ℕ → ℕ → ℕ) (hX : XofStreams X) (a : Request) (v : alloc.vec.Vec Std.U8)
    (hk : signing.SigningKey.from_prepared v.slice = ok (some key.runtimeKey))
    (hloop : ∀ (mu : Std.Array Std.U8 64#usize) (he : Std.Array Std.U8 40#usize),
      bytesOf mu.val = (a.input key.mathKey.t).mu X →
      bytesOf he.val = (a.input key.mathKey.t).hedged X →
      ∀ b, DirectOutput.BufOK key.mathKey.t.n b →
        attempt_loop src key.runtimeKey mu he 0#u64 b = fail .integerOverflow) :
    sign_prepared src v.slice a.ctx a.msg a.seed = fail .integerOverflow := by
  have hin := key.mathKey.setup.guarantee.in_range
  have hvl := key.view.1
  obtain ⟨_, h9, h10⟩ := DirectOutput.sigLength_val _ hin
  have hsl : ∃ len : Std.Usize, signing.signature_len key.runtimeKey.logn = ok (some len) ∧
      len.val = Output.sigLength (Storage.degreeOf key.mathKey.t.logn) := by
    unfold signing.signature_len
    rcases hin.1 with h' | h'
    · refine ⟨666#usize, ?_, by rw [h9 h']; rfl⟩
      rw [hvl, h']; rfl
    · refine ⟨1280#usize, ?_, by rw [h10 h']; rfl⟩
      rw [hvl, h']; rfl
  obtain ⟨len, hlen, hval⟩ := hsl
  obtain ⟨work, hw, hww, hwc⟩ := SignEntry.workspace_new key.runtimeKey.logn
    (by rw [hvl]; exact hin.1)
  obtain ⟨out, hv, _, hout⟩ := exists_ok_of_spec
    (alloc.vec.from_elem_spec core.clone.CloneU8 0#u8 len rfl)
  rw [hvl] at hww hwc
  have hsid := domain_failure src key X hX a len hlen hval out.slice work hout hww hwc hloop
  rw [sign_prepared_eq src _ _ _ _ _ hk]
  unfold sign
  simp only [hw, bind_ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch, hlen, hv,
    lift, alloc.vec.Vec.deref_mut, sign_into_eq, uncurry_apply_pair, hsid, bind_fail]

/-- With the original stream initializer the entire conclusion concerns
the extracted public entry point and its own extracted attempt loop. -/
theorem sign_prepared_failure_original (key : PreparedKey n)
    (X : List ℕ → ℕ → ℕ) (hX : XofStreams X) (a : Request) (v : alloc.vec.Vec Std.U8)
    (hk : signing.SigningKey.from_prepared v.slice = ok (some key.runtimeKey))
    (hloop : ∀ (mu : Std.Array Std.U8 64#usize) (he : Std.Array Std.U8 40#usize),
      bytesOf mu.val = (a.input key.mathKey.t).mu X →
      bytesOf he.val = (a.input key.mathKey.t).hedged X →
      ∀ b, DirectOutput.BufOK key.mathKey.t.n b →
        signing.attempt_loop key.runtimeKey mu he 0#u64 b = fail .integerOverflow) :
    signing.sign_prepared v.slice a.ctx a.msg a.seed = fail .integerOverflow :=
  sign_prepared_failure signing.pseudorandom_stream key X hX a v hk hloop

end FalconQ64.Refine.WithSource
