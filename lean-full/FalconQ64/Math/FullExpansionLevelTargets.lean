/-
The signing transforms themselves meet the centered target condition.
At a hash that returns a point, both candidate layouts now give D.7
without a separate hypothesis on the computed target.
-/
import FalconQ64.Math.FullExpansionLevelRound
import FalconQ64.Math.FullExpansionLevelTraces
import FalconQ64.Math.FullExpansionLevel
import FalconQ64.Math.Output
import FalconQ64.Spec.UnboundedHash

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Level

open FalconQ64.Spec.Walk
open FalconQ64.Spec.Storage (ExpandedKey)
open FalconQ64.Spec.KeyDomain (Poly KeyCond)
open FalconQ64.Math.WalkError
open FalconQ64.Cert.Online (tauR RotationClose uR)
open FalconQ64.Spec.SignAttempt (SignTarget candidateMap)
open FalconQ64.Spec.DirectSigner (signTargetAt)
open FalconQ64.Spec.SignLoop (hashToPoint hashToPointUnbounded HashTerminates)
open FalconQ64.Spec.Storage (degreeOf)

noncomputable section

variable {S : Tables} {t : ExpandedKey} {n k d p : ℕ} {f g F G : Poly n}
  {b : Bool} {res : ℕ → ℤ} {z : History} {x : WalkPoly ℤ}

theorem represent {l : List ℤ} (hl : l.length = n) (p : ℤ → Prop) (hb : ∀ v ∈ l, p v) :
    ∃ a : Poly n, l = List.ofFn a ∧ ∀ k, p (a k) := by
  subst n
  refine ⟨l.get,?_,fun k => hb _ (List.get_mem l k)⟩
  apply List.ext_getElem (by simp)
  intro i hi hi'
  simp

theorem centered_at (a : Poly n) (i : ℕ) :
    |(List.ofFn fun j => Spec.Output.cent 12289 (a j)).getD i 0| ≤ 6144 := by
  rcases Math.Walk.mw_getD_mem_or (List.ofFn fun j => Spec.Output.cent 12289 (a j)) i 0 with hv|he
  · obtain ⟨j,hj⟩ := List.mem_ofFn.mp hv
    rw [← hj,abs_le]
    unfold Spec.Output.cent
    push_cast
    split <;> constructor <;> omega
  · rw [he]
    norm_num

theorem Machine.target (h : Machine S t f g F G) (salt c : List ℕ)
    (hl : c.length = t.n) (hc : ∀ v ∈ c, v < 12289) : Centered (signTargetAt t salt c).tg := by
  have hd : t.n = 512 ∨ t.n = 1024 := by
    rw [h.ctx.cert.factors.degree]
    exact h.ctx.cert.key.deg
  obtain ⟨_,_,hf,hF,_,_,_,_,_,_,hfb,hFb,_⟩ := h.storage
  obtain ⟨cf,hcf,hcs⟩ := represent
    (show (c.map (fun i : ℕ => (i:ℤ))).length = t.n by rw [List.length_map,hl])
    (fun v => 0 ≤ v ∧ v < 12289) (by
      intro v hv
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
      exact ⟨by positivity,by exact_mod_cast hc w hw⟩)
  obtain ⟨ff,hff,hfs⟩ := represent hf (fun v => |v| < 12289) (by
    intro v hv
    have := hfb _ hv
    rw [abs_lt]
    omega)
  obtain ⟨FF,hFF,hFs⟩ := represent hF (fun v => |v| < 12289) (by
    intro v hv
    have := hFb _ hv
    rw [abs_lt]
    omega)
  obtain ⟨h₁,h₀⟩ := Math.Output.signing_centers_spec t.n hd cf ff FF hcs hfs hFs
  intro i
  change |(Spec.SignLoop.signCenters t c).2.getD i 0| ≤ 6144 ∧
    |(Spec.SignLoop.signCenters t c).1.getD i 0| ≤ 6144
  unfold Spec.SignLoop.signCenters
  dsimp only
  rw [hcf,hff,hFF,h₀,h₁]
  exact ⟨centered_at (fun j => -Spec.KeyDomain.negMul cf FF j) i,
    centered_at (Spec.KeyDomain.negMul cf ff) i⟩

def Recorded {σ : Type} (S : Tables) (t : ExpandedKey) (n : ℕ) (st : SignTarget)
    (draw : σ → ℕ → ℤ → Draw σ) (s : σ) (a : Spec.SignLoop.Attempt (List ℕ))
    (zs : List ℤ) (rest : List ℕ) :=
  ∃ out s', Agreement S t n st.tg draw s s' out zs ∧
    RootRound t n out.right.ret ∧
    (∀ i < n/2, ExtraRoot t n out.right.ret i) ∧
    traces (Spec.Fixed.fixedArith S t) n st.tg (fun i => zs.getD i 0) =
      traces (fxArith S t) n st.tg (fun i => zs.getD i 0) ∧
    a = .done (candidateMap S t st zs) rest

def Both (S : Tables) (t : ExpandedKey) (n : ℕ) (st : SignTarget) :=
  Centered st.tg ∧
  (∀ u rest : List ℕ, u.length = Spec.DirectSigner.directStreamLen n →
    Recorded S t n st (Spec.DirectSigner.directDraw (degreeOf t.logn) t.leaves)
      (Spec.DirectSigner.directStart (u ++ rest))
      (Spec.DirectSigner.directStreamAttempt S t st (u ++ rest))
      (DirectCandidate.candPath S t st.tg u) rest) ∧
  (∀ u rest : List ℕ, u.length = Spec.IndependentSigner.directStreamLen n →
    Recorded S t n st (Spec.IndependentSigner.directDraw (degreeOf t.logn) t.leaves)
      (Spec.IndependentSigner.directStart (u ++ rest))
      (Spec.IndependentSigner.directStreamAttempt S t st (u ++ rest))
      (IndependentCandidate.candPath S t st.tg u) rest)

theorem Machine.both (h : Machine S t f g F G) {st : SignTarget} (hc : Centered st.tg) :
    Both S t n st := by
  refine ⟨hc,?_,?_⟩
  · intro u rest hu
    obtain ⟨out,s,ha,hs⟩ := h.shared st u rest hc hu
    refine ⟨out,s,ha,h.ctx.root_round _,h.extra_drive ha,h.traces hc ha.support,?_⟩
    simp only [Spec.DirectSigner.directStreamAttempt,ha.actual,hs]
  · intro u rest hu
    obtain ⟨out,s,ha,hs,_⟩ := h.independent st u rest hc hu
    refine ⟨out,s,ha,h.ctx.root_round _,h.extra_drive ha,h.traces hc ha.support,?_⟩
    simp only [Spec.IndependentSigner.directStreamAttempt,ha.actual,hs]

theorem Machine.hash (h : Machine S t f g F G) (salt : List ℕ)
    {c : List ℕ} {read : ℕ → ℕ} {K : ℕ} (he : hashToPoint t.n K read = some c) :
    Both S t n (signTargetAt t salt c) := by
  obtain ⟨hl,hc⟩ := Spec.SignLoop.hashToPoint_range _ _ _ _ he
  exact h.both (h.target salt c hl hc)

/-- No global limit on hash words is needed. The returned candidate
still has its ordinary accept/retry outcome. -/
theorem Machine.attempt (h : Machine S t f g F G) (salt : List ℕ) {read : ℕ → ℕ}
    (ht : HashTerminates t.n read) :
    ∃ st, (hashToPointUnbounded t.n read).map (signTargetAt t salt) = some st ∧ Both S t n st := by
  obtain ⟨K,c,hc⟩ := ht
  exact ⟨signTargetAt t salt c,by rw [Spec.SignLoop.hashToPointUnbounded_eq_of_some hc]; rfl,
    h.hash salt hc⟩


/-- One valid key gives a single prepared record. Both layouts obey
the word bounds for every hash that returns, at the actual salt and
computed target. No bound on hash work occurs in the key hypotheses. -/
theorem admission_candidates {xof : Spec.Expand.Xof} {tabs : Spec.Expand.Tables}
    {P : ℕ → ℤ} {raw : List ℕ} (hx : Theorem1.SeedBytes xof)
    (hc : CertifiedTables tabs P S) (he : Spec.KeyDomain.Encoded n raw f g F)
    (hu : UnitModQ f) (hk : KeyCond n f g F G) :
    ∃ t, Admission xof tabs (Cert.Projection.kappaTrue S.slope) raw f g F G t ∧
      Machine S t f g F G ∧ CenterEstimate S t f g F G ∧
      ∀ (salt : List ℕ) (read : ℕ → ℕ), HashTerminates t.n read →
        ∃ st, (hashToPointUnbounded t.n read).map (signTargetAt t salt) = some st ∧
          Both S t n st := by
  obtain ⟨t,ha,hm,hc,_,_⟩ := admission_and_levels hx hc he hu hk
  exact ⟨t,ha,hm,hc,fun salt _ ht => hm.attempt salt ht⟩

end

end FalconQ64.Math.FullExpansion.Level
