/-
Theorem 2, b4413e1. The translation is loaded from the build profile.
This file concerns the allocating and caller-buffer preparation routines.
It does not read a leaf random stream.
-/
import FalconQ64.Math.FullExpansionAdmission
import FalconQ64.Refine.Prepare
import FalconQ64.Refine.TreeNode

set_option autoImplicit false

open Aeneas Aeneas.Std Result

namespace FalconQ64.Refine.FullExpansion

open falcon_scalar
open FalconQ64.Spec FalconQ64.Spec.KeyDomain FalconQ64.Spec.Expand
open FalconQ64.Math.FullExpansion (Admission keyBytes keyBytes_eq)
open FalconQ64.Refine.Prepare (ShakeRefines codeTables WorkOK)

/-- Proposition 1 for the translated diagonal split. -/
theorem rounded_pair_refines (x y : Std.U128) (phase : Std.I128)
    (hx : 16 * 2 ^ 64 < x.val ∧ x.val < 2 ^ 88)
    (hy : 16 * 2 ^ 64 < y.val ∧ y.val < 2 ^ 88)
    (hp : -2 ^ 64 < phase.val ∧ phase.val < 2 ^ 64) :
    ∃ a b w, preparation.strict_tree.rounded_pair x y phase = ok (a, b, w) ∧
      (a.val, b.val, w.val) = Spec.TreeNode.roundedPair x.val y.val phase.val 1 ∧
      min x.val y.val ≤ a.val ∧ a.val ≤ max x.val y.val ∧
      min x.val y.val ≤ b.val ∧ b.val ≤ max x.val y.val := by
  obtain ⟨⟨a, b, w⟩, he, hs⟩ := exists_ok_of_spec
    (Refine.TreeNode.rounded_pair_triple x y phase (by omega) (by omega) hp.1 hp.2)
  have ha : a.val = Spec.TreeNode.pairLeft x.val y.val := congrArg Prod.fst hs
  have hb : b.val = Spec.TreeNode.pairRight x.val y.val := congrArg (fun r => r.2.1) hs
  refine ⟨a, b, w, he, hs, ?_⟩
  rw [ha, hb]
  exact Math.pair_preserves_range _ _ hx.1 hx.2 hy.1 hy.2

variable {xof : Xof} {n : ℕ} {f g F G : Poly n}

/-- Theorem 2, arbitrary byte slices, including malformed inputs.
The result is always an Aeneas ok, with precisely the option returned by
the mathematical expansion after serialization. -/
theorem theorem2 (hX : ShakeRefines xof) (raw : Slice Std.U8) :
    ∃ r, preparation.prepare_key_q64 raw = ok r ∧
      r.map (fun v => bytesOf v.val) =
        (prepare xof codeTables true (bytesOf raw.val)).map Storage.encode ∧
      (r = none ↔ prepare xof codeTables true (bytesOf raw.val) = none) := by
  obtain ⟨r, hr, hm⟩ := Prepare.prepare_key_q64_spec xof hX raw
  refine ⟨r, hr, hm, ?_⟩
  cases r <;> cases h : prepare xof codeTables true (bytesOf raw.val) <;>
    simp [h] at hm ⊢

private theorem bytes_injective : Function.Injective bytesOf := by
  intro a b h
  induction a generalizing b with
  | nil => cases b <;> simp [bytesOf] at h ⊢
  | cons x xs ih =>
    cases b with
    | nil => simp [bytesOf] at h
    | cons y ys =>
      change x.val :: bytesOf xs = y.val :: bytesOf ys at h
      rw [List.cons.injEq] at h
      exact congrArg₂ List.cons (UScalar.eq_of_val_eq h.1) (ih h.2)

/-- One record shared by both entry points. Exact equality of the actual
U8 lists includes the unchanged suffix for every valid output capacity. -/
def IntoSame (raw : Slice Std.U8) (n : ℕ) (v : alloc.vec.Vec Std.U8) : Prop :=
  ∀ (out : Slice Std.U8) (w : preparation.ExpandWorkspace),
    WorkOK w → w.logn.val = logn n → keyBytes n ≤ out.length →
    ∃ out' w', preparation.prepare_key_q64_into raw out w = ok (true, out', w') ∧
      out'.length = out.length ∧ out'.val.take (keyBytes n) = v.val ∧
      out'.val.drop (keyBytes n) = out.val.drop (keyBytes n)

/-- The workspace contract follows from the extracted constructor. -/
theorem workspace_initialized (hn : n = 512 ∨ n = 1024) (lg : Std.Usize)
    (hl : lg.val = logn n) :
    ∃ w, preparation.ExpandWorkspace.new lg = ok (some w) ∧
      WorkOK w ∧ w.logn.val = logn n := by
  have hd : lg.val = 9 ∨ lg.val = 10 := by
    rw [hl]
    rcases hn with rfl | rfl
    · exact Or.inl Math.Theorem1.t1_log2_512
    · exact Or.inr Math.Theorem1.t1_log2_1024
  obtain ⟨w, hw, hl', hgood⟩ := Prepare.workspace_new_spec lg hd
  exact ⟨w, hw, hgood, by rw [hl', hl]⟩

/-- The prefix and suffix of the caller's buffer, using the actual
returned value of the *same* expansion in both runs. -/
theorem into_same (hX : ShakeRefines xof) (raw : Slice Std.U8)
    (hE : Encoded n (bytesOf raw.val) f g F)
    (t : Storage.ExpandedKey) (ht : prepare xof codeTables true (bytesOf raw.val) = some t)
    (v : alloc.vec.Vec Std.U8) (hv : bytesOf v.val = Storage.encode t) :
    IntoSame raw n v := by
  intro out w hw hl hout
  rw [← keyBytes_eq hE.deg] at hout ⊢
  obtain ⟨⟨b, o', w'⟩, hr, hp⟩ :=
    exists_ok_of_spec (Prepare.prepare_key_q64_into_spec xof hX raw out w hw)
  unfold Prepare.IntoPost at hp
  rw [Math.Theorem1.decodeInputs_of_encoded hE] at hp
  simp only [] at hp
  rw [ite_eq_right (by push Not; exact ⟨hout, hl⟩)] at hp
  obtain ⟨hsize, hdrop, hiff, hsome, _⟩ := hp
  have hb : b = true := hiff.mpr (by rw [ht]; rfl)
  subst b
  exact ⟨o', w', hr, hsize, bytes_injective ((hsome t ht).trans hv.symm), hdrop⟩

/-- The allocating call, the reader on exactly those bytes, and the
caller-buffer call all refer to one expanded key. -/
structure CodeSuccess (raw : Slice Std.U8) (n : ℕ) (t : Storage.ExpandedKey)
    (v : alloc.vec.Vec Std.U8) (key : signing.SigningKey) : Prop where
  allocated : preparation.prepare_key_q64 raw = ok (some v)
  bytes : bytesOf v.val = Storage.encode t
  length : v.val.length = keyBytes n
  reader : ∀ s : Slice Std.U8, s.val = v.val → signing.SigningKey.from_prepared s = ok (some key)
  view : KeyView key t
  raw_fg : RawFG key t
  into : IntoSame raw n v

/-- Refinement lemma for any successful expansion in the numerical domain. -/
theorem code_of_admission (hX : ShakeRefines xof) (raw : Slice Std.U8)
    (hE : Encoded n (bytesOf raw.val) f g F)
    {κ : ℕ → ℝ} {t : Storage.ExpandedKey}
    (ha : Admission xof codeTables κ (bytesOf raw.val) f g F G t) :
    ∃ v key, CodeSuccess raw n t v key := by
  obtain ⟨r, hr, hv, _⟩ := theorem2 hX raw
  rw [ha.prepared] at hv
  cases r with
  | none => simp at hv
  | some v =>
    simp only [Option.map_some, Option.some.injEq] at hv
    have hd : Storage.decode (bytesOf v.slice.val) = some t := by
      change Storage.decode (bytesOf v.val) = some t
      rw [hv, ha.decoded]
    obtain ⟨key, hkey, hview, hfg⟩ := from_prepared_rawFG v.slice t hd
    refine ⟨v, key, hr, hv, ?_, ?_, hview, hfg, into_same hX raw hE t ha.prepared v hv⟩
    · rw [← StorageAux.bytesOf_length, hv, ha.bytes]
    · intro s hs
      rw [Slice.ext s v.slice hs]
      exact hkey

/-- Theorem 2 on the exact key domain of Theorem 1. -/
theorem theorem2_valid (hX : ShakeRefines xof) (raw : Slice Std.U8)
    (hE : Encoded n (bytesOf raw.val) f g F)
    (hu : Math.FullExpansion.UnitModQ f) (hK : KeyCond n f g F G) :
    ∃ t v key,
      Admission xof codeTables Tree.kappaCode (bytesOf raw.val) f g F G t ∧
      CodeSuccess raw n t v key := by
  obtain ⟨t, ht⟩ := Math.FullExpansion.theorem1 (tabs := codeTables) (κ := Tree.kappaCode)
    (Prepare.shakeRefines_seedBytes xof hX)
    Refine.Spectrum.twiddleTable_close Refine.Spectrum.selfadjConsts_eq
    Refine.Tree.phaseTable_bounded Refine.Tree.phaseTable_close hE hu hK
  obtain ⟨v, key, hcode⟩ := code_of_admission hX raw hE ht
  exact ⟨t, v, key, ht, hcode⟩

/-- The entire support of the law of the translated preparation routine
consists of successful returns. This excludes failure and divergence as well
as numerical rejection. -/
theorem support_success (hX : ShakeRefines xof) (μ : PMF (Slice Std.U8))
    (valid : ∀ raw ∈ μ.support, Math.FullExpansion.Valid (bytesOf raw.val)) :
    ∀ r ∈ (μ.map preparation.prepare_key_q64).support, ∃ v, r = ok (some v) := by
  intro r hr
  rw [PMF.support_map] at hr
  obtain ⟨raw, hraw, rfl⟩ := hr
  obtain ⟨n, f, g, F, G, hE, hu, hK⟩ := valid raw hraw
  obtain ⟨t, v, key, _, hcode⟩ := theorem2_valid hX raw hE hu hK
  exact ⟨v, hcode.allocated⟩

theorem no_rejection (hX : ShakeRefines xof) (μ : PMF (Slice Std.U8))
    (valid : ∀ raw ∈ μ.support, Math.FullExpansion.Valid (bytesOf raw.val)) :
    (μ.map preparation.prepare_key_q64) (ok none) = 0 := by
  by_contra hn
  obtain ⟨v, hv⟩ := support_success hX μ valid _ ((PMF.mem_support_iff _ _).mpr hn)
  cases Result.ok_injective hv

end FalconQ64.Refine.FullExpansion
