/-
Couple the complete adaptive tape program to the translated public API.
For this deterministic realization only the tapes reached before stopping
or completion must match their labeled SHAKE prefixes. Their probability
law in the fresh-randomness experiment is a separate matter.
-/
import FalconQ64.Refine.CheckedExecution
import FalconQ64.Refine.FullRustState
import FalconQ64.Refine.FullRustRegistration

set_option autoImplicit false

namespace FalconQ64.Refine.CheckedOutput

open Aeneas Aeneas.Std Result falcon_scalar
open FalconQ64.Spec
open FalconQ64.Spec.DirectSigner (XofStreams ClearOk ShakeRefines prepXof saltLen
  attemptStreamPrefix streamDelivers)
open FalconQ64.Spec.WalkSampler (directStreamLen)
open FalconQ64.Math.CheckedCalls
open FalconQ64.Math.FullQueryProcess (Stop lastCounter executeQueries)
open FalconQ64.Math.FullRetry (executeWithExit)
open RustForgery (PreparedKey attemptTargetUnbounded_witness)
open RustQueries (Reply)

variable {n : ℕ}

/-- Only the actually used tapes must be present and agree with the
labeled SHAKE streams and with the externally supplied readers. -/
def Aligned (X : List ℕ → ℕ → ℕ) (t : Storage.ExpandedKey) (a : Request) (L : ℕ)
    (read : List ℕ → shake.Shake256Reader) (zs : List (List ℕ)) : Prop :=
  Reached X t (a.input t) L ∧
  ∀ k ≤ firstStop (outcomes X t (a.input t) L),
    let z := attemptStreamPrefix X (a.input t) k L
    zs[k]? = some z ∧ streamDelivers (read z) z

/-- One adaptive request. Every supported initial buffer state yields the
same response and retry count, including the checked failure case. -/
theorem aligned_result (key : PreparedKey n) (X : List ℕ → ℕ → ℕ)
    (hX : XofStreams X) (hc : ClearOk)
    (raw : Slice Std.U8) (v : alloc.vec.Vec Std.U8)
    (hv : preparation.prepare_key_q64 raw = ok (some v))
    (hk : signing.SigningKey.from_prepared v.slice = ok (some key.runtimeKey))
    (a : Request) (L : ℕ) (hl : saltLen + directStreamLen key.mathKey.t.n ≤ L)
    (read : List ℕ → shake.Shake256Reader) (zs : List (List ℕ))
    (ha : Aligned X key.mathKey.t a L read zs) :
    let p := reply (outcomes X key.mathKey.t (a.input key.mathKey.t) L)
    execute raw a = some p ∧
    ∀ s, report (executeWithExit
      (fun _ b z => (FullRust.fresh key a.raw read b z).1)
      (fun _ b z => (FullRust.fresh key a.raw read b z).2) 0 lastCounter s zs) = p := by
  have hn := DirectOutput.inRange_n _ key.mathKey.setup.guarantee.in_range
  have hr := run_of_reached X key.mathKey.t hn (a.input key.mathKey.t) L hl ha.1
  let f := outcomes X key.mathKey.t (a.input key.mathKey.t) L
  let m := firstStop f
  have hrun : Run X key.mathKey.t (a.input key.mathKey.t) L m (f m) := hr
  refine ⟨execute_of_run key X hX hc raw v hv hk a hrun, ?_⟩
  intro s
  refine report_of_path _ _ (f m) m s zs hrun.bound hrun.stop ?_
  intro k hkm
  let z := attemptStreamPrefix X (a.input key.mathKey.t) k L
  obtain ⟨hz, hreader⟩ := ha.2 k hkm
  obtain ⟨st, ht, ⟨rest, hd⟩, hg⟩ := hrun.step k hkm
  obtain ⟨K, hK⟩ := attemptTargetUnbounded_witness _ _ _ _ _ ht
  have hs : saltLen ≤ z.length := by
    rw [show z.length = L from SignLoop.prefixBytes_length _ _]
    omega
  refine ⟨z, hz, ?_⟩
  intro b
  have hb : DirectOutput.BufOK key.mathKey.t.n b.val := by
    rw [Math.CandidateDist.tn_eq key.mathKey.setup]
    exact b.property
  exact RustForgery.observeAttempt_eq key X hX hc (a.input key.mathKey.t) _
    (FullRust.hashRequest_spec X hX _ _ key.view a.raw SignEntry.domain).2
    b.val hb K z hs _ hreader st hK _ rest hd hg

/-- Mathematical public replies used to specify which rows were reached. -/
noncomputable def expectedReplies (X : List ℕ → ℕ → ℕ) (t : Storage.ExpandedKey)
    (adv : List Reply → Request) (L : ℕ) (pre : List Reply) : Reply :=
  reply (outcomes X t ((adv pre).input t) L)

/-- The exact tape interpreter used by the fresh-reader experiment. -/
noncomputable def tapeCalls (key : PreparedKey n) (adv : List Reply → Request)
    (read : List ℕ → shake.Shake256Reader) (stop : Stop) :=
  executeQueries (fun obs _ s z => (FullRust.fresh key (adv obs).raw read s z).1)
    (fun obs _ s z => (FullRust.fresh key (adv obs).raw read s z).2) stop

/-- The public API and executeQueries with arbitrary private initial
buffers agree on every aligned run. This includes adaptively stopped
runs and an independent fresh counter for each new request. -/
theorem executeQueries_of_installed (key : PreparedKey n) (X : List ℕ → ℕ → ℕ)
    (hX : XofStreams X) (hc : ClearOk)
    (raw : Slice Std.U8) (v : alloc.vec.Vec Std.U8)
    (hv : preparation.prepare_key_q64 raw = ok (some v))
    (hk : signing.SigningKey.from_prepared v.slice = ok (some key.runtimeKey))
    (adv : List Reply → Request) (L : ℕ) (hl : saltLen + directStreamLen key.mathKey.t.n ≤ L)
    (read : List ℕ → shake.Shake256Reader) (stop : Stop)
    (obs : List Reply) (s : FullRust.State n) (rows : List (List (List ℕ)))
    (ha : GoodRows (fun pre => Aligned X key.mathKey.t (adv pre) L read)
      (expectedReplies X key.mathKey.t adv L) stop obs rows) :
    publicCalls (fun pre => execute raw (adv pre)) stop rows.length obs =
      some (tapeCalls key adv read stop obs s rows) :=
  executeQueries_of_good
    (fun pre _ b z => (FullRust.fresh key (adv pre).raw read b z).1)
    (fun pre _ b z => (FullRust.fresh key (adv pre).raw read b z).2)
    _ _ _ stop (fun pre zs => aligned_result key X hX hc raw v hv hk (adv pre) L hl read zs)
    obs s rows ha

/-- End-to-end deterministic version under the mathematical key conditions
of the full manuscript. The preparation and parsing equations are derived
from registration. The number of calls is independent of the number of
attempts used in each row. -/
theorem executeQueries_public (X : List ℕ → ℕ → ℕ)
    (hX : XofStreams X) (hc : ClearOk) (hP : ShakeRefines (prepXof X))
    (input : FullRust.KeyInput n X) (adv : List Reply → Request) (L : ℕ)
    (read : List ℕ → shake.Shake256Reader) (stop : Stop)
    (s : FullRust.State n) (rows : List (List (List ℕ))) :
    let key := FullRust.install hP input
    saltLen + directStreamLen key.mathKey.t.n ≤ L →
    GoodRows (fun pre => Aligned X key.mathKey.t (adv pre) L read)
      (expectedReplies X key.mathKey.t adv L) stop [] rows →
    publicCalls (fun pre => execute input.raw (adv pre)) stop rows.length [] =
      some (tapeCalls key adv read stop [] s rows) := by
  intro key hl ha
  obtain ⟨v, hv, _, hk⟩ := FullRust.key_entry hP input
  exact executeQueries_of_installed key X hX hc input.raw v hv hk adv L hl read stop [] s rows ha

end FalconQ64.Refine.CheckedOutput
