/-
The preparation theorem for all byte slices and the numerical
certificate on the resulting record. No public-key hash agreement is
used for numerical admission.
-/
import FalconQ64.Refine.FullExpansionFactor
import FalconQ64.Refine.FullExpansionRootPrefix
import FalconQ64.Refine.FullInvSqrt
import FalconQ64.Refine.FullGram
import FalconQ64.Refine.FullGramBind
import FalconQ64.Refine.FullProjection
import FalconQ64.Refine.FullRustKey

set_option autoImplicit false

open Aeneas Aeneas.Std Result

namespace FalconQ64.Refine.FullExpansion

open falcon_scalar
open FalconQ64.Spec FalconQ64.Spec.KeyDomain
open FalconQ64.Spec.DirectSigner (directCodeTables prepXof)
open FalconQ64.Math.FullExpansion (Admission Traversal UnitModQ Valid)
open FalconQ64.Math.FullExpansion.Factor (Certificate)

variable {X : List ℕ → ℕ → ℕ}

noncomputable def preparedBytes (raw : Slice Std.U8) : Result (Option (List ℕ)) :=
  Aeneas.Std.bind (preparation.prepare_key_q64 raw) fun r =>
    ok (r.map fun v => bytesOf v.val)

theorem ExternalPrefix.byte_equality (hp : ExternalPrefix X) (raw : Slice Std.U8) :
    preparedBytes raw =
      ok ((Expand.prepare (prepXof X) Prepare.codeTables true
        (bytesOf raw.val)).map Storage.encode) := by
  obtain ⟨r, hr, he, _⟩ := hp.all_inputs raw
  unfold preparedBytes
  rw [hr, bind_ok, he]
  rfl

/-- The actual allocated output, the workspace entry, the parsed key and
the certified mathematical quantities have a common witness. -/
structure Preparation (X : List ℕ → ℕ → ℕ) : Prop where
  all_inputs : ∀ raw, preparedBytes raw =
    ok ((Expand.prepare (prepXof X) Prepare.codeTables true
      (bytesOf raw.val)).map Storage.encode)
  valid : ∀ {n : ℕ} (raw : Slice Std.U8) (f g F G : Poly n),
    Encoded n (bytesOf raw.val) f g F → UnitModQ f → KeyCond n f g F G →
    ∃ a bytes k,
      Admission (prepXof X) Prepare.codeTables Refine.Tree.kappaCode (bytesOf raw.val) f g F G a ∧
      CodeSuccess raw n a bytes k ∧ prepareAndRead raw = ok (some k) ∧
      Roots k a f g F G ∧ Nodes k a f g F G ∧ Widths k a f g ∧
      Traversal directCodeTables a f g F G ∧ ExecutableEstimate k a f g F G ∧
      Certificate directCodeTables a f g F G
  cross_fft : ∀ {n : ℕ} (raw : Slice Std.U8) (f g F G : Poly n),
    Encoded n (bytesOf raw.val) f g F → UnitModQ f → KeyCond n f g F G →
    CrossFFT.Certificate raw f g F G
  workspace : ∀ {n : ℕ}, n = 512 ∨ n = 1024 → ∀ lg : Std.Usize, lg.val = logn n →
    ∃ w, preparation.ExpandWorkspace.new lg = ok (some w) ∧
      Prepare.WorkOK w ∧ w.logn.val = logn n
  sound : ∀ {raw : Slice Std.U8} {key : signing.SigningKey},
    prepareAndRead raw = ok (some key) →
    ∃ (n : ℕ) (f g F G : Poly n) (t : Storage.ExpandedKey) (v : alloc.vec.Vec Std.U8),
      CodeSuccess raw n t v key ∧ Encoded n (bytesOf raw.val) f g F ∧
      Matching n f g (publicKey n f g) ∧
      (∀ i, |G i| ≤ 127) ∧ negMul f G - negMul g F = qConst n ∧
      sqNorm f + sqNorm g ≤ (Sstar : ℤ) ∧
      t.f = List.ofFn f ∧ t.bigF = List.ofFn F ∧
      t.h = (List.ofFn (publicKey n f g)).map Storage.hStored
  projections : PublicTables
  leaf_loop : ∀ x : Std.U128, Refine.InvSqrt.LoopEstimate x
  zero_failure : ∀ μ : PMF (Slice Std.U8), (∀ sk ∈ μ.support, Valid (bytesOf sk.val)) →
    (μ.map (fun sk => failed (prepareAndRead sk))) true = 0

theorem ExternalPrefix.preparation (hp : ExternalPrefix X) : Preparation X :=
  ⟨hp.byte_equality, fun _ _ _ _ _ he hu hk => hp.tree_with_factors _ he hu hk,
    fun _ _ _ _ _ he hu hk => CrossFFT.valid_key he hu hk,
    workspace_initialized, fun {_ _} h => hp.read_ntru h, appendix_b3,
    Refine.InvSqrt.loop_for_diagonal_full, hp.no_failure⟩

end FalconQ64.Refine.FullExpansion
