/-
Theorem `thm:admission` ("Key expansion without additional numerical rejection").

Paper: `implementation.tex` (`thm:admission`): for a correctly encoded secret key with
  `fG − gF = q`, `f` invertible modulo `q`, `|F_i|, |G_i| ≤ 127`, `S ≤ 16822`, `T ≤ 16823`,
  "Algorithm~`alg:expand` terminates with a valid compact expanded key, and all numerical checks
  succeed under the fixed-point semantics of Appendix~`sec:point-primitives` and with sufficient
  working memory. The stored root and internal multipliers obey the error bounds of
  Appendix~`sec:expansion-word-ranges`. The standard deviations represented by the stored words lie between 1.27 and 1.821, with relative error below 2^-52 at degree 512 and 2^-51 at
  degree 1024 compared with their ideal values" [Table `tab:prep-errors`: root component
  2^-38.76 / 2^-36.09, internal multiplier 2^-52.06 / 2^-50.89]. The last sentence (no additional
  numerical rejection under any key distribution) follows since expansion succeeds on every key
  of the domain.
  Proof: `preparation.tex` §`sec:admission-proof`, word ranges §`sec:expansion-word-ranges`.
  Ideal values: `construction.tex` (`σ_sig`; an ideal leaf with diagonal `D` has standard deviation
  `σ_sig/√D`); Algorithm `alg:expand` `Visit` (children `C = (x+y)/2`, `H = 2xy/(x+y)`, multiplier
  `sgn(x−y) |r| κ_{k,j}` with `r = (x−y)/(x+y)`, leaves `t` and `n−1−t`).
Rust: `preparation/mod.rs::prepare_key_q64`.

The key domain is that of `Spec/KeyDomain.lean` (`Encoded ∧ Matching ∧ KeyCond`, exact
arithmetic, `S ≤ 16822`, `T ≤ 16823`); the public key `h` of `Matching` is not an input of the
code, which computes it. The stored 64-byte hash of the public key is copied into the record
(`hashPub_eq`); the expansion does not check it, so Theorem `thm:admission` has no hypothesis on it (the
signing theorems assume it, `Math.SignerSetup.hash_ok`). The public tables enter through
hypotheses only:
`TwiddleClose` (the certificate predicate of `Cert/Twiddle.lean`), `tabs.selfadj = refConsts` (the
constants of the self-adjoint transform of `A` are the reference constants of
`Math/SelfAdjoint.lean`), `PhaseBounded` (|PHASE| < 2^64) and `PhaseClose` (the projection words are within `3u/4` of real factors `κ` with `|κ| ≤ 1`, the
form of the projection certificate `Cert/Projection.lean`).
The multiplier error is stated for every such `κ`, so it holds for the true projection factors
as soon as the projection certificate applies to them.

The ideal tree (`idealLevel`, `idealLeaf`, `idealCoeff`, `idealLeafSigma`, `sigmaSig`) and the bounds
`nodeErrBound`, `sigmaErrBound`, `sigmaCanonBound`, `nodeScale` are defined in
`Math/TreeError.lean`; the tree Spec is
`Spec.Tree.buildLayout`. The ideal tree is written in the index layout of the code's work
array, so leaf slot `p` and node slot `nodeSlot logn d p j` are compared with the ideal value
computed by the same split pattern.
-/
import FalconQ64.Spec.Expand
import FalconQ64.Math.Spectrum
import FalconQ64.Math.Storage
import FalconQ64.Math.TreeLayout
import FalconQ64.Math.TreeError
import FalconQ64.Math.Gram
import FalconQ64.Math.KeyCondition

namespace FalconQ64.Math.Theorem1

open FalconQ64.Spec FalconQ64.Spec.Expand FalconQ64.Spec.Storage FalconQ64.Spec.Tree FalconQ64.Cert.Twiddle
open FalconQ64.Spec.KeyDomain (Poly Encoded Matching KeyCond logn fieldLen secretBits storedHash encodePublic)
open FalconQ64.Math.Spectrum (slotDiag slotMult keySpectrum)

/-! ### Hypotheses on the public tables -/

/-- Every phase word read by the tree has magnitude below `2^64` (`Refine.Tree`). -/
def PhaseBounded (phase : ℕ → ℤ) : Prop := ∀ i < 512, -(2 : ℤ) ^ 64 < phase i ∧ phase i < 2 ^ 64

/-- The phase words approximate real projection factors `κ_i`, `|κ_i| ≤ 1`, within
`u/4 + u/2` (primitive.tex; certificate `Cert/Projection.lean`). -/
def PhaseClose (phase : ℕ → ℤ) (kappa : ℕ → ℝ) : Prop :=
  ∀ i, 1 ≤ i → i < 512 → |(phase i : ℝ) / 2 ^ 64 - kappa i| ≤ 3 / 4 * Math.Spectrum.u ∧ |kappa i| ≤ 1

/-- The modelled SHAKE256 returns 40 bytes when asked for a seed of a byte message (true for
the opaque `preparation.shake` under `Refine.Prepare.ShakeRefines`, whose output is an
`Array U8 40`; `Refine.Prepare.shakeRefines_seedBytes`). -/
def SeedBytes (xof : Xof) : Prop :=
  ∀ m : List ℕ, (∀ x ∈ m, x < 256) → m.length ≤ 2 ^ 16 →
    (xof m 40).length = 40 ∧ ∀ x ∈ xof m 40, x < 256

/-! ### The printed bounds -/

/-- Table `tab:prep-errors`, root component: `2^-38.76` (n = 512), `2^-36.09` (n = 1024). -/
noncomputable def rootErrBound (n : ℕ) : ℝ :=
  if n = 512 then (2 : ℝ) ^ (-(3876 : ℝ) / 100) else (2 : ℝ) ^ (-(3609 : ℝ) / 100)

/-- Root component magnitudes (implementation.tex): 6781.5 / 19138.6. -/
noncomputable def rootMagnitude (n : ℕ) : ℝ := if n = 512 then 67815 / 10 else 191386 / 10

/-- Everything Theorem `thm:admission` asserts about the expanded record `t` of the key `(f, g, F, G, h)`:
the record of the code (InRange: what the signer accepts), its content, the stricter word ranges
of §`sec:expansion-word-ranges`, the error bounds of Table `tab:prep-errors` against the ideal values, the standard-deviation interval
and the relative standard-deviation error (Theorem `thm:admission`'s `2^-52` / `2^-51`, and the canonical bound of §`sec:expansion-word-ranges`
`2^-53.01` / `2^-51.86`, which the center-error proof uses). -/
structure Guarantee (kappa : ℕ → ℝ) (compact : Bool) {n : ℕ} (f g F G : Poly n)
    (h : Fin n → ℕ) (hashPub seed : List ℕ) (t : ExpandedKey) : Prop where
  in_range : InRange t
  logn_eq : t.logn = logn n
  compact_eq : t.compact = compact
  h_eq : t.h = (List.ofFn h).map hStored
  f_eq : t.f = List.ofFn f
  bigF_eq : t.bigF = List.ofFn F
  hashPub_eq : t.hashPub = hashPub
  seed_eq : t.seed = seed
  root_magnitude : ∀ x ∈ t.roots, |(x : ℝ)| < rootMagnitude n * 2 ^ 64
  node_magnitude : ∀ m ∈ t.nodes, |(m : ℝ)| < nodeScale compact
  root_error : ∀ j < n / 2,
    |(t.roots.getD j 0 : ℝ) / 2 ^ 64 - (slotMult f g (KeyDomain.crossPoly f g F G) j).re|
        ≤ rootErrBound n ∧
      |(t.roots.getD (n / 2 + j) 0 : ℝ) / 2 ^ 64 - (slotMult f g (KeyDomain.crossPoly f g F G) j).im|
        ≤ rootErrBound n
  node_error : ∀ d p j, Math.Storage.NodeIndex (logn n) d p j →
    |(t.nodes.getD (nodeSlot (logn n) d p j) 0 : ℝ) / nodeScale compact
        - idealCoeff kappa (slotDiag f g) (n / 2) d p j| ≤ nodeErrBound n
  sigma_range : ∀ i < n,
    (127 : ℝ) / 100 ≤ 2 ^ 64 / (t.leaves.getD i 0 : ℝ) ∧ 2 ^ 64 / (t.leaves.getD i 0 : ℝ) ≤ 1821 / 1000
  sigma_error : ∀ i < n,
    |2 ^ 64 / (t.leaves.getD i 0 : ℝ) - idealLeafSigma (slotDiag f g) n i|
      < sigmaErrBound n * idealLeafSigma (slotDiag f g) n i
  sigma_canon : ∀ i < n,
    |2 ^ 64 / (t.leaves.getD i 0 : ℝ) - idealLeafSigma (slotDiag f g) n i|
      ≤ sigmaCanonBound n * idealLeafSigma (slotDiag f g) n i
  sigma_canon_strict : ∀ i < n,
    |2 ^ 64 / (t.leaves.getD i 0 : ℝ) - idealLeafSigma (slotDiag f g) n i|
      < sigmaCanonBound n * idealLeafSigma (slotDiag f g) n i

/-! ### The pieces on the key domain -/

/-! Helper lemmas. -/

theorem t1_getD_lt {α : Type _} (l : List α) (d : α) (i : ℕ) (h : i < l.length) : l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem t1_getD_ge {α : Type _} (l : List α) (d : α) (i : ℕ) (h : l.length ≤ i) : l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h, Option.getD_none]

theorem t1_getD_ofFn {α : Type _} {n : ℕ} (G : Fin n → α) (d : α) (i : ℕ) :
    (List.ofFn G).getD i d = if h : i < n then G ⟨i, h⟩ else d := by
  split_ifs with h
  · rw [t1_getD_lt _ _ _ (by simpa using h)]; simp
  · rw [t1_getD_ge _ _ _ (by simp; omega)]

theorem t1_map_range_ofFn {α : Type _} {n : ℕ} (F : ℕ → α) (G : Fin n → α) (h : ∀ i : Fin n, F i = G i) :
    (List.range n).map F = List.ofFn G := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  exact h ⟨i, by simpa using h1⟩

theorem t1_mem_getD {α : Type _} (l : List α) (d x : α) (hx : x ∈ l) : ∃ i < l.length, l.getD i d = x := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  exact ⟨i, hi, t1_getD_lt _ _ _ hi⟩

theorem t1_getD_map_asSigned (l : List ℕ) (k : ℕ) :
    (l.map (asSigned 128)).getD k 0 = asSigned 128 (l.getD k 0) := by
  rcases lt_or_ge k l.length with hk | hk
  · rw [t1_getD_lt _ _ _ (by simpa using hk), t1_getD_lt _ _ _ hk, List.getElem_map]
  · rw [t1_getD_ge _ _ _ (by simpa using hk), t1_getD_ge _ _ _ hk]
    unfold asSigned; norm_num

theorem t1_bitAt_take (l : List ℕ) (m k : ℕ) (hk : k < 8 * m) :
    KeyDomain.bitAt (l.take m) k = KeyDomain.bitAt l k := by
  unfold KeyDomain.bitAt
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega)]

theorem t1_field_take (l : List ℕ) (m bits i : ℕ) (h : (i + 1) * bits ≤ 8 * m) :
    KeyDomain.field (l.take m) bits i = KeyDomain.field l bits i := by
  unfold KeyDomain.field
  apply Finset.sum_congr rfl
  intro b hb
  rw [Finset.mem_range] at hb
  rw [t1_bitAt_take]
  have : i * bits + bits = (i + 1) * bits := by ring
  omega

theorem t1_signedSpec_seg (data : List ℕ) (o fl n bits : ℕ) (h8 : n * bits ≤ 8 * fl)
    (f : Fin n → ℤ) (hf : ∀ i : Fin n, f i = KeyDomain.toSigned bits (KeyDomain.field (data.drop o) bits i)) :
    signedSpec (Storage.segment data o fl) n bits = List.ofFn f := by
  unfold signedSpec unpackSpec Storage.segment
  rw [List.map_map]
  apply t1_map_range_ofFn
  intro i
  simp only [Function.comp]
  rw [t1_field_take _ _ _ _ (le_trans (Nat.mul_le_mul_right bits i.isLt) h8), hf i]

theorem t1_signedBytes_seg (raw : List ℕ) (o n : ℕ) (hl : o + n ≤ raw.length) (F : Fin n → ℤ)
    (hF : ∀ i : Fin n, F i = KeyDomain.toSigned 8 (raw.getD (o + i) 0)) :
    signedBytesSpec (Storage.segment raw o n) = List.ofFn F := by
  unfold signedBytesSpec Storage.segment
  apply List.ext_getElem (by simp; omega)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_take, List.getElem_drop, List.getElem_ofFn]
  have hi : i < n := by simpa using h2
  rw [hF ⟨i, hi⟩, t1_getD_lt _ _ _ (by simp; omega)]

theorem t1_log2_512 : Nat.log2 512 = 9 := by rw [show (512 : ℕ) = 2 ^ 9 by norm_num, Nat.log2_two_pow]

theorem t1_log2_1024 : Nat.log2 1024 = 10 := by rw [show (1024 : ℕ) = 2 ^ 10 by norm_num, Nat.log2_two_pow]

theorem t1_decodeAt (n lg bits fl : ℕ) (raw : List ℕ)
    (hfl : n * bits / 8 = fl) (hrl : raw.length = 1 + 2 * fl + n + 64) :
    decodeAt n lg bits raw =
      some { n := n, logn := lg, field := fl, f := signedSpec (segment raw 1 fl) n bits,
             g := signedSpec (segment raw (1 + fl) fl) n bits,
             bigF := signedBytesSpec (segment raw (1 + 2 * fl) n),
             hashed := raw.drop (1 + 2 * fl + n) } := by
  unfold decodeAt
  simp only [hfl]
  rw [ite_eq_right (by simp [hrl])]

/-- Decoding accepts every correct encoding and returns its fields and the stored hash (Spec
side). -/
theorem decodeInputs_of_encoded {n : ℕ} {raw : List ℕ} {f g F : Poly n}
    (hE : Encoded n raw f g F) :
    decodeInputs raw =
      some { n := n, logn := logn n, field := fieldLen n, f := List.ofFn f, g := List.ofFn g,
             bigF := List.ofFn F, hashed := storedHash n raw } := by
  obtain ⟨hdeg, _, htag, hrl, hf, hg, hF⟩ := hE
  have key : ∀ (bits : ℕ), secretBits n = bits → n * bits ≤ 8 * fieldLen n →
      n * bits / 8 = fieldLen n →
      decodeAt n (logn n) bits raw =
        some { n := n, logn := logn n, field := fieldLen n, f := List.ofFn f, g := List.ofFn g,
               bigF := List.ofFn F, hashed := storedHash n raw } := by
    intro bits hb h8 hfl
    rw [t1_decodeAt n (logn n) bits (fieldLen n) raw hfl hrl]
    rw [t1_signedSpec_seg raw 1 (fieldLen n) n bits h8 f (fun i => by rw [hf i, hb]),
      t1_signedSpec_seg raw (1 + fieldLen n) (fieldLen n) n bits h8 g (fun i => by rw [hg i, hb]),
      t1_signedBytes_seg raw (1 + 2 * fieldLen n) n (by omega) F hF]
    rfl
  rcases hdeg with rfl | rfl
  · have hl : logn 512 = 9 := t1_log2_512
    rw [hl] at htag key ⊢
    norm_num at htag
    unfold decodeInputs
    rw [htag]
    exact key 6 (by unfold secretBits; simp) (by unfold fieldLen secretBits; norm_num)
      (by unfold fieldLen secretBits; norm_num)
  · have hl : logn 1024 = 10 := t1_log2_1024
    rw [hl] at htag key ⊢
    norm_num at htag
    unfold decodeInputs
    rw [htag]
    exact key 5 (by unfold secretBits; simp) (by unfold fieldLen secretBits; norm_num)
      (by unfold fieldLen secretBits; norm_num)

/-- Algorithm `alg:expand` from `ln:recover` to `ln:gram` on the key domain: the Gram recovery (`bind_lifted`, the norm check
and `cross_coefficients`, Spec `strictCross`) accepts and returns the public key `h` and the
exact `B = F f* + G g*` (from `strictCross_complete`, `crossCond_of_keyDomain`,
`publicCond_eq_publicKey` and `matching_eq_publicKey`). -/
theorem strictCross_keyDomain {n : ℕ} (f g F G : Poly n) (h : Fin n → ℕ)
    (hM : Matching n f g h) (hK : KeyCond n f g F G)
    (hf8 : ∀ i, -128 ≤ f i ∧ f i ≤ 127) (hg8 : ∀ i, -128 ≤ g i ∧ g i ≤ 127) :
    Gram.strictCross (List.ofFn f) (List.ofFn g) (List.ofFn F) =
      some (List.ofFn h, List.ofFn (KeyDomain.crossPoly f g F G)) := by
  obtain ⟨d, hd, h9, rfl⟩ : ∃ d, d ≤ 10 ∧ 9 ≤ d ∧ n = 2 ^ d := by
    rcases hK.deg with h | h
    · exact ⟨9, by norm_num, le_rfl, by rw [h]; norm_num⟩
    · exact ⟨10, le_rfl, by norm_num, by rw [h]; norm_num⟩
  have hc := Math.Gram.crossCond_of_keyDomain d hd f g F G hK hM.f_unit
  have e1 : ∀ a : Poly (2 ^ d), Math.Gram.intCoeff (List.ofFn a) = Math.Gram.ofFin a := by
    intro a; funext k; unfold Math.Gram.intCoeff Math.Gram.ofFin; exact t1_getD_ofFn a 0 k
  have hF8 : ∀ x ∈ List.ofFn F, -128 ≤ x ∧ x ≤ 127 := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    have := abs_le.mp (hK.F_small i)
    constructor <;> linarith [this.1, this.2]
  obtain ⟨P, hP, hsc⟩ := Math.Gram.strictCross_complete d hd h9 (List.ofFn f) (List.ofFn g) (List.ofFn F)
    (by simp) (by simp) (by simp)
    (fun x hx => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; exact hf8 i)
    (fun x hx => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; exact hg8 i)
    hF8 (Math.Gram.ofFin G) (by rw [e1, e1, e1]; exact hc)
  rw [e1, e1] at hP
  have hPh : P = List.ofFn h := by
    rw [Math.Gram.publicCond_eq_publicKey d hd f g hM.f_unit P hP,
      Math.Gram.matching_eq_publicKey _ f g h hM]
  rw [hsc, e1, e1, e1, hPh]
  congr 2
  exact t1_map_range_ofFn _ _ (fun k => Math.Gram.crossPoly_ofFin d f g F G k)

/-- Algorithm `alg:expand`, the Gram words on the key domain: `gram_coefficients` (Spec `gramA`) on the work
buffer of `bind_lifted` returns the first `n/2` coefficients of `A = f f* + g g*`, the input
`gramInput` of the self-adjoint transform (`Math.Spectrum.gramA_eq_gramInput`). -/
theorem gramA_keyDomain {n : ℕ} (f g F G : Poly n) (hK : KeyCond n f g F G)
    (hf8 : ∀ i, -128 ≤ f i ∧ f i ≤ 127) (hg8 : ∀ i, -128 ≤ g i ∧ g i ≤ 127) :
    (fun i => (Gram.gramA n (Gram.bindLifted (List.ofFn f) (List.ofFn g) (List.ofFn F)).2.1).getD i 0) =
      Math.Spectrum.gramInput f g := by
  obtain ⟨d, hd, h9, rfl⟩ : ∃ d, d ≤ 10 ∧ 9 ≤ d ∧ n = 2 ^ d := by
    rcases hK.deg with h | h
    · exact ⟨9, by norm_num, le_rfl, by rw [h]; norm_num⟩
    · exact ⟨10, le_rfl, by norm_num, by rw [h]; norm_num⟩
  have hF8 : ∀ i, -128 ≤ F i ∧ F i ≤ 127 := by
    intro i
    have := abs_le.mp (hK.F_small i)
    constructor <;> linarith [this.1, this.2]
  exact Math.Spectrum.gramA_eq_gramInput d h9 hd f g F hf8 hg8 hF8

/-- Algorithm `alg:expand` at `ln:spectra` and `ln:root-div` on the key domain: the spectrum of the decoded key (Gram words from the
self-adjoint transform of `A`, the root words from `B`) is `keySpectrum`
(`Math.Spectrum.keySpectrum_eq_evaluate`) and reports no failure (`root_range`). The transform
constants are the reference ones (`hC`). -/
theorem evaluate_keyDomain (T : Spectrum.Table126) (hT : TwiddleClose T)
    (C : FalconQ64.Spec.SelfAdjoint.Consts) (hC : C = FalconQ64.Math.SelfAdjoint.refConsts) {n : ℕ}
    (f g F G : Poly n) (hK : KeyCond n f g F G)
    (hf8 : ∀ i, -128 ≤ f i ∧ f i ≤ 127) (hg8 : ∀ i, -128 ≤ g i ∧ g i ≤ 127) :
    Spectrum.evaluate T C n (Nat.log2 n)
        (fun i => (Gram.gramA n (Gram.bindLifted (List.ofFn f) (List.ofFn g) (List.ofFn F)).2.1).getD i 0)
        (fun i => (List.ofFn (KeyDomain.crossPoly f g F G)).getD i 0) = keySpectrum T f g F G ∧
      (keySpectrum T f g F G).bad = false := by
  have e : ∀ a : Poly n, (fun i => (List.ofFn a).getD i 0) = Math.Spectrum.extend a := by
    intro a; funext i; rw [t1_getD_ofFn]; unfold Math.Spectrum.extend; rfl
  have hlog : Nat.log2 n = Math.Spectrum.saDepth n := by
    rcases hK.deg with h | h <;> rw [h] <;> simp [Math.Spectrum.saDepth, t1_log2_512, t1_log2_1024]
  obtain ⟨-, -, -, -, hbad⟩ := Math.Spectrum.root_range T hT hK
  refine ⟨?_, hbad⟩
  rw [gramA_keyDomain f g F G hK hf8 hg8, e (KeyDomain.crossPoly f g F G), hlog, hC,
    Math.Spectrum.keySpectrum_eq_evaluate]

/-- Shape of the tree output at the two degrees (corollary of `buildLayout_shape`). -/
theorem tree_shape (phase : ℕ → ℤ) (compact : Bool) (diag : List ℤ)
    (hN : diag.length = 256 ∨ diag.length = 512) :
    (buildLayout phase compact diag).leaves.length = 2 * diag.length ∧
      (buildLayout phase compact diag).nodes.length = numNodes (Nat.log2 (2 * diag.length)) := by
  rcases hN with h | h
  · obtain ⟨a, b⟩ := buildLayout_shape phase compact diag 8 (by rw [h]; norm_num) (by norm_num)
    rw [a, b, h, show 2 * 256 = 512 by norm_num, t1_log2_512]
    norm_num
  · obtain ⟨a, b⟩ := buildLayout_shape phase compact diag 9 (by rw [h]; norm_num) (by norm_num)
    rw [a, b, h, show 2 * 512 = 1024 by norm_num, t1_log2_1024]
    norm_num

/-- Every leaf word lies in the decoder interval `[V₋, V₊]` (`buildLayout_leaves_mem`). -/
theorem tree_leaves_mem (phase : ℕ → ℤ) (compact : Bool) (diag : List ℤ)
    (v : ℕ) (hv : v ∈ (buildLayout phase compact diag).leaves) :
    (isigmaBounds (treeDegree (2 * diag.length))).1 ≤ v ∧
      v ≤ (isigmaBounds (treeDegree (2 * diag.length))).2 := by
  exact buildLayout_leaves_mem phase compact diag v hv

/-- On admitted root diagonals (`16·2^64 < D < 2^88`, `root_diagonal`) the tree reports no
failure and every node word reads back as a signed integer of magnitude below `2^(64−c)`
(corollary of `buildLayout_admitted` at the two degrees). -/
theorem tree_admitted (phase : ℕ → ℤ) (hP : PhaseBounded phase) (compact : Bool)
    (diag : List ℤ) (hN : diag.length = 256 ∨ diag.length = 512)
    (hadm : ∀ x ∈ diag, 16 * 2 ^ 64 < x ∧ x < 2 ^ 88) :
    (buildLayout phase compact diag).bad = false ∧
      ∀ w ∈ (buildLayout phase compact diag).nodes,
        w < 2 ^ 128 ∧ |(asSigned 128 w : ℝ)| < nodeScale compact := by
  have hadm' := buildLayout_admitted phase hP compact diag
  obtain ⟨h1, h2⟩ : (buildLayout phase compact diag).bad = false ∧
      ∀ w ∈ (buildLayout phase compact diag).nodes,
        w < 2 ^ 128 ∧ |asSigned 128 w| < 2 ^ (64 - (if compact then 1 else 0)) ∧
          asSigned (96 - 32 * (if compact then 1 else 0)) w = asSigned 128 w := by
    rcases hN with h | h
    · exact hadm' 8 (by rw [h]; norm_num) (by norm_num) (by norm_num) hadm
    · exact hadm' 9 (by rw [h]; norm_num) (by norm_num) (by norm_num) hadm
  refine ⟨h1, fun w hw => ⟨(h2 w hw).1, ?_⟩⟩
  have hz := (h2 w hw).2.1
  cases compact
  · simp only [Bool.false_eq_true, ite_false, Nat.sub_zero] at hz
    unfold nodeScale
    simp only [Bool.false_eq_true, ite_false]
    exact_mod_cast hz
  · simp only [ite_true] at hz
    unfold nodeScale
    simp only [ite_true]
    exact_mod_cast hz

/-- `PHASE` words are within half a Q96-to-Q64 step of the projection words: the exact rounding
fact `|phaseOf P i · 2^32 − P i| ≤ 2^31` (with the projection certificate `|P i/2^96 − κ_i| ≤ u/4`
this gives `PhaseClose` with `3u/4`; `Refine.Tree.phaseTable_close`). -/
theorem phaseOf_round (P : ℕ → ℤ) (i : ℕ) : |phaseOf P i * 2 ^ 32 - P i| ≤ 2 ^ 31 := by
  unfold phaseOf
  rw [abs_le]
  have e1 : (2 : ℤ) ^ 31 = 2147483648 := by norm_num
  have e2 : (2 : ℤ) ^ 32 = 4294967296 := by norm_num
  rw [e1, e2]
  constructor <;> omega

/-- The root words of a key in the domain are admitted and their list has `n/2` entries. -/
theorem t1_diag_facts (T : Spectrum.Table126) (hT : TwiddleClose T) {n : ℕ} (f g F G : Poly n)
    (hK : KeyCond n f g F G) :
    (keySpectrum T f g F G).diagonal.length = n / 2 ∧
      (∀ x ∈ (keySpectrum T f g F G).diagonal, 16 * 2 ^ 64 < x ∧ x < 2 ^ 88) := by
  obtain ⟨-, hl, -, -, -⟩ := Math.Spectrum.root_range T hT hK
  refine ⟨hl, fun x hx => ?_⟩
  obtain ⟨j, hj, rfl⟩ := t1_mem_getD _ 0 x hx
  obtain ⟨d1, d2, -⟩ := Math.Spectrum.root_diagonal T hT hK j (by rw [← hl]; exact hj)
  exact ⟨d1, d2⟩

theorem t1_diag_len (T : Spectrum.Table126) (hT : TwiddleClose T) {n : ℕ} (f g F G : Poly n)
    (hK : KeyCond n f g F G) :
    (keySpectrum T f g F G).diagonal.length = 256 ∨ (keySpectrum T f g F G).diagonal.length = 512 := by
  rw [(t1_diag_facts T hT f g F G hK).1]
  rcases hK.deg with h | h <;> rw [h] <;> norm_num

/-- The record that `expand` returns on the key domain. -/
def t1Rec (tabs : Tables) (compact : Bool) {n : ℕ} (f g F G : Poly n) (h : Fin n → ℕ)
    (hashPub seed : List ℕ) : ExpandedKey :=
  ExpandedKey.mk (Nat.log2 n) compact ((List.ofFn h).map hStored) (List.ofFn f) (List.ofFn F)
    (keySpectrum tabs.twiddle f g F G).roots
    (buildLayout tabs.phase compact (keySpectrum tabs.twiddle f g F G).diagonal).leaves
    ((buildLayout tabs.phase compact (keySpectrum tabs.twiddle f g F G).diagonal).nodes.map (asSigned 128))
    hashPub seed

/-- `expand` on the key domain, with its record written out. -/
theorem t1_expand_eq (tabs : Tables) (hT : TwiddleClose tabs.twiddle)
    (hC : tabs.selfadj = FalconQ64.Math.SelfAdjoint.refConsts) (hP : PhaseBounded tabs.phase) (compact : Bool) {n : ℕ}
    (f g F G : Poly n) (h : Fin n → ℕ)
    (hM : Matching n f g h) (hK : KeyCond n f g F G)
    (hf8 : ∀ i, -128 ≤ f i ∧ f i ≤ 127) (hg8 : ∀ i, -128 ≤ g i ∧ g i ≤ 127)
    (hashPub seed : List ℕ) :
    expand tabs compact (List.ofFn f) (List.ofFn g) (List.ofFn F) hashPub seed =
      some (t1Rec tabs compact f g F G h hashPub seed) := by
  obtain ⟨e1, e2⟩ := evaluate_keyDomain tabs.twiddle hT tabs.selfadj hC f g F G hK hf8 hg8
  have htree := (tree_admitted tabs.phase hP compact _ (t1_diag_len tabs.twiddle hT f g F G hK)
    (t1_diag_facts tabs.twiddle hT f g F G hK).2).1
  unfold expand
  rw [strictCross_keyDomain f g F G h hM hK hf8 hg8]
  simp only [List.length_ofFn, e1, e2, htree, Bool.false_eq_true, ite_false]
  rfl

theorem t1_two_pow_log2 {n : ℕ} (hn : n = 512 ∨ n = 1024) : 2 ^ Nat.log2 n = n := by
  rcases hn with rfl | rfl
  · rw [t1_log2_512]; norm_num
  · rw [t1_log2_1024]; norm_num

/-- The record of `t1_expand_eq` is in range. -/
theorem t1_inRange (tabs : Tables) (hT : TwiddleClose tabs.twiddle)
    (hP : PhaseBounded tabs.phase) (compact : Bool) {n : ℕ} (f g F G : Poly n) (h : Fin n → ℕ)
    (hM : Matching n f g h) (hK : KeyCond n f g F G)
    (hf8 : ∀ i, -128 ≤ f i ∧ f i ≤ 127)
    (hashPub seed : List ℕ) (hhp : hashPub.length = 64 ∧ ∀ x ∈ hashPub, x < 256)
    (hs : seed.length = 40 ∧ ∀ x ∈ seed, x < 256) :
    InRange (t1Rec tabs compact f g F G h hashPub seed) := by
  have hn := hK.deg
  obtain ⟨hrl, hdl, -, hrr, -⟩ := Math.Spectrum.root_range tabs.twiddle hT hK
  have hdlen := t1_diag_len tabs.twiddle hT f g F G hK
  obtain ⟨hlv, hnd⟩ := tree_shape tabs.phase compact _ hdlen
  have hadm := (tree_admitted tabs.phase hP compact _ hdlen (t1_diag_facts tabs.twiddle hT f g F G hK).2).2
  have h2 : 2 * (n / 2) = n := by rcases hn with rfl | rfl <;> norm_num
  rw [hdl, h2] at hlv hnd
  unfold InRange ExpandedKey.n t1Rec
  simp only []
  rw [t1_two_pow_log2 hn]
  refine ⟨?_, by simp, by simp, by simp, hrl, hlv, by simp [hnd], hhp.1, hs.1, ?_, ?_, ?_, ?_, ?_, ?_,
    hhp.2, hs.2⟩
  · rcases hn with rfl | rfl
    · left; exact t1_log2_512
    · right; exact t1_log2_1024
  · intro x hx
    simp only [List.mem_map, List.mem_ofFn] at hx
    obtain ⟨y, ⟨i, rfl⟩, rfl⟩ := hx
    have hi := hM.canonical i
    unfold hStored keyQ
    unfold KeyDomain.q at hi
    split_ifs with h0 <;> omega
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact ⟨(hf8 i).1, by linarith [(hf8 i).2]⟩
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    have := abs_le.mp (hK.F_small i)
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := t1_mem_getD _ 0 x hx
    exact hrr j (by rw [← hrl]; exact hj)
  · intro v hv
    have := tree_leaves_mem tabs.phase compact _ v hv
    rw [hdl, h2] at this
    have hd : treeDegree n = degreeOf (Nat.log2 n) := by
      rcases hn with rfl | rfl
      · rw [t1_log2_512]; rfl
      · rw [t1_log2_1024]; rfl
    rw [← hd]; exact this
  · intro m hm
    simp only [List.mem_map] at hm
    obtain ⟨w, hw, rfl⟩ := hm
    have hz := (hadm w hw).2
    have habs : |asSigned 128 w| < 2 ^ (nodeBits compact - 1) := by
      have : |((asSigned 128 w : ℤ) : ℝ)| < 2 ^ (nodeBits compact - 1) := by
        refine lt_of_lt_of_le hz ?_
        unfold nodeScale nodeBits slotBytes
        cases compact <;> norm_num
      exact_mod_cast this
    exact ⟨by linarith [neg_abs_le (asSigned 128 w)], lt_of_le_of_lt (le_abs_self _) habs⟩

/-- `prepare` on a correct encoding is `expand` of the decoded fields and the stored hash. -/
theorem t1_prepare_eq (xof : Xof) (tabs : Tables) (compact : Bool) {n : ℕ} {raw : List ℕ}
    {f g F : Poly n} (hE : Encoded n raw f g F) :
    FalconQ64.Spec.Expand.prepare xof tabs compact raw =
      FalconQ64.Spec.Expand.expand tabs compact (List.ofFn f) (List.ofFn g)
        (List.ofFn F) (storedHash n raw) (expansionSeed xof raw (fieldLen n)) := by
  unfold FalconQ64.Spec.Expand.prepare
  rw [decodeInputs_of_encoded hE]

/-- Stored hash, seed and coefficient ranges of a correct encoding. -/
theorem t1_encoded_facts (xof : Xof) (hX : SeedBytes xof) {n : ℕ} {raw : List ℕ}
    {f g F : Poly n} (hE : Encoded n raw f g F) :
    ((storedHash n raw).length = 64 ∧ ∀ x ∈ storedHash n raw, x < 256) ∧
      ((expansionSeed xof raw (fieldLen n)).length = 40 ∧
        ∀ x ∈ expansionSeed xof raw (fieldLen n), x < 256) ∧
      (∀ i, -128 ≤ f i ∧ f i ≤ 127) ∧ (∀ i, -128 ≤ g i ∧ g i ≤ 127) := by
  have hfl : fieldLen n ≤ 640 := by
    rcases hE.deg with h | h <;> rw [h] <;> unfold fieldLen secretBits <;> norm_num
  have hsb : (2 : ℤ) ^ (secretBits n - 1) ≤ 32 := by unfold secretBits; split_ifs <;> norm_num
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · unfold storedHash; rw [List.length_drop, hE.raw_len]; omega
  · intro x hx; exact hE.raw_bytes x (List.mem_of_mem_drop hx)
  · unfold expansionSeed
    refine hX _ ?_ ?_
    · intro x hx
      exact hE.raw_bytes x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
    · have : (Storage.segment raw 1 (2 * fieldLen n)).length ≤ 2 * fieldLen n := List.length_take_le _ _
      omega
  · intro i
    obtain ⟨a1, a2, -, -⟩ := Math.KeyCondition.encoded_fg_range hE i
    constructor <;> linarith
  · intro i
    obtain ⟨-, -, a1, a2⟩ := Math.KeyCondition.encoded_fg_range hE i
    constructor <;> linarith

/-! ### Theorem `thm:admission` -/

/-- **Theorem `thm:admission`** (implementation.tex, from its second sentence): for every
correctly encoded private key in the key domain, with public key `h = g/f` (`Matching`), the
expansion (`prepare`, i.e. Algorithm `alg:expand` = Rust `prepare_key_q64`) succeeds, so no additional
numerical check rejects, and the expanded record satisfies `Guarantee`: in range, the stored
root and internal multipliers within Table `tab:prep-errors` of their ideal values, the
represented standard deviations in `[1.27, 1.821]` with relative error below `2^-52` / `2^-51`. The format
flag `compact` is a parameter (the code uses `compact = true`). -/
theorem theorem1 (xof : Xof) (hX : SeedBytes xof) (tabs : Tables) (hT : TwiddleClose tabs.twiddle)
    (hC : tabs.selfadj = FalconQ64.Math.SelfAdjoint.refConsts) (hP : PhaseBounded tabs.phase) (kappa : ℕ → ℝ) (hκ : PhaseClose tabs.phase kappa)
    (compact : Bool) {n : ℕ} {raw : List ℕ} {f g F G : Poly n} {h : Fin n → ℕ}
    (hE : Encoded n raw f g F) (hM : Matching n f g h) (hK : KeyCond n f g F G) :
    ∃ t, prepare xof tabs compact raw = some t ∧
      Guarantee kappa compact f g F G h (storedHash n raw) (expansionSeed xof raw (fieldLen n)) t := by
  have hn := hK.deg
  obtain ⟨hhp, hs, hf8, hg8⟩ := t1_encoded_facts xof hX hE
  rw [t1_prepare_eq xof tabs compact hE,
    t1_expand_eq tabs hT hC hP compact f g F G h hM hK hf8 hg8 _ _]
  refine ⟨_, rfl, ?_⟩
  set sp := keySpectrum tabs.twiddle f g F G with hsp
  obtain ⟨hrl, hdl, hmag, -, -⟩ := Math.Spectrum.root_range tabs.twiddle hT hK
  obtain ⟨hdlen, hadm⟩ := t1_diag_facts tabs.twiddle hT f g F G hK
  have hN : 0 < n / 2 := by rcases hn with h | h <;> rw [h] <;> norm_num
  -- the ideal root diagonal and the root hypotheses of the tree lemmas
  have ha : ∀ i < n / 2, 0 < slotDiag f g i := by
    intro i hi
    obtain ⟨d1, -, d3⟩ := Math.Spectrum.root_diagonal tabs.twiddle hT hK i hi
    have h0 : 0 ≤ slotDiag f g i :=
      add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
    rcases h0.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h, mul_zero, sub_zero] at d3
      have hD : (0 : ℝ) < ((sp.diagonal.getD i 0 : ℤ) : ℝ) / 2 ^ 64 := by
        apply div_pos _ (by positivity)
        exact_mod_cast (show (0 : ℤ) < sp.diagonal.getD i 0 by linarith)
      have := abs_pos.mpr hD.ne'
      linarith
  have he0 : 0 ≤ Math.Spectrum.eta n := by
    obtain ⟨-, -, d3⟩ := Math.Spectrum.root_diagonal tabs.twiddle hT hK 0 hN
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_neg_of_pos hneg (ha 0 hN)
    linarith [abs_nonneg (((sp.diagonal.getD 0 0 : ℤ) : ℝ) / 2 ^ 64 - slotDiag f g 0)]
  have hroot : ∀ i < n / 2, |(sp.diagonal.getD i 0 : ℝ) / 2 ^ 64 - slotDiag f g i| ≤
      Math.Spectrum.eta n * slotDiag f g i := fun i hi =>
    (Math.Spectrum.root_diagonal tabs.twiddle hT hK i hi).2.2
  have hNr : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hN
  have hS : ∑ i ∈ Finset.range (n / 2), slotDiag f g i ≤ (n / 2 : ℕ) * 16823 := by
    have hsum := Math.Spectrum.slotDiag_sum hn f g id
    simp only [id] at hsum
    have hSm := Math.KeyCondition.Smean_le hK
    unfold KeyDomain.Smean KeyDomain.Sstar at hSm
    rw [one_div, inv_mul_le_iff₀ hNr] at hSm
    rw [hsum]
    push_cast at hSm
    linarith
  have hT' : ∑ i ∈ Finset.range (n / 2), (12289 : ℝ) ^ 2 / slotDiag f g i ≤ (n / 2 : ℕ) * 16823 := by
    have hsum := Math.Spectrum.slotDiag_sum hn f g (fun x => (12289 : ℝ) ^ 2 / x)
    have hTm := Math.KeyCondition.rootMean_recip_le hK
    unfold KeyDomain.Tmean KeyDomain.Tstar KeyDomain.q at hTm
    rw [one_div, inv_mul_le_iff₀ hNr] at hTm
    rw [hsum]
    push_cast at hTm
    linarith
  have he1 := Math.Spectrum.eta_le_etaRootBound n hn
  have hκ' : ∀ i, 1 ≤ i → i < 512 →
      |(tabs.phase i : ℝ) / 2 ^ 64 - kappa i| ≤ 3 / 4 * uT ∧ |kappa i| ≤ 1 := by
    intro i h1 h2
    have := hκ i h1 h2
    unfold Math.Spectrum.u at this
    unfold uT
    exact this
  have hrb : Math.Spectrum.e0Bound n ≤ rootErrBound n := by
    unfold rootErrBound
    rcases hn with h | h
    · rw [ite_eq_left h, h]; exact Math.Spectrum.e0Bound_512
    · rw [ite_eq_right (by omega), h]; exact Math.Spectrum.e0Bound_1024
  have hlog : logn n = Nat.log2 n := rfl
  refine
    { in_range := t1_inRange tabs hT hP compact f g F G h hM hK hf8 _ _ hhp hs
      logn_eq := rfl
      compact_eq := rfl
      h_eq := rfl
      f_eq := rfl
      bigF_eq := rfl
      hashPub_eq := rfl
      seed_eq := rfl
      root_magnitude := ?_
      node_magnitude := ?_
      root_error := ?_
      node_error := ?_
      sigma_range := ?_
      sigma_error := ?_
      sigma_canon := ?_
      sigma_canon_strict := ?_ }
  · simp only [t1Rec]
    intro x hx
    obtain ⟨j, hj, rfl⟩ := t1_mem_getD _ 0 x hx
    rw [hrl] at hj
    obtain ⟨m1, m2⟩ := hmag j hj
    unfold rootMagnitude
    rcases hn with h | h
    · rw [ite_eq_left h]; exact m1 h
    · rw [ite_eq_right (by omega)]; exact m2 h
  · simp only [t1Rec]
    intro m hm
    simp only [List.mem_map] at hm
    obtain ⟨w, hw, rfl⟩ := hm
    exact ((tree_admitted tabs.phase hP compact _ (t1_diag_len tabs.twiddle hT f g F G hK) hadm).2 w hw).2
  · intro j hj
    obtain ⟨r1, r2⟩ := Math.Spectrum.root_component_error tabs.twiddle hT hK j hj
    exact ⟨r1.trans hrb, r2.trans hrb⟩
  · intro d p j hidx
    simp only [t1Rec]
    rw [t1_getD_map_asSigned]
    exact tree_node_error n hn tabs.phase hP kappa hκ' compact (slotDiag f g) ha hS hT' sp.diagonal hdlen
      hadm (Math.Spectrum.eta n) he0 he1 hroot d p j hidx
  · intro i hi
    exact (tree_leaf_sigma n hn tabs.phase compact (slotDiag f g) ha hS hT' sp.diagonal hdlen hadm
      (Math.Spectrum.eta n) he0 he1 hroot i hi).1
  · intro i hi
    exact (tree_leaf_sigma n hn tabs.phase compact (slotDiag f g) ha hS hT' sp.diagonal hdlen hadm
      (Math.Spectrum.eta n) he0 he1 hroot i hi).2.1
  · intro i hi
    exact (tree_leaf_sigma n hn tabs.phase compact (slotDiag f g) ha hS hT' sp.diagonal hdlen hadm
      (Math.Spectrum.eta n) he0 he1 hroot i hi).2.2
  · intro i hi
    exact (tree_leaf_sigma_strict n hn tabs.phase compact (slotDiag f g) ha hS hT' sp.diagonal hdlen hadm
      (Math.Spectrum.eta n) he0 he1 hroot i hi).2.2
