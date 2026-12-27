/-
The whole key expansion as one Spec function.

Paper: `implementation.tex` Algorithm `alg:expand`:
  decoding and the encoding checks, `ln:recover` and `ln:gram` (exact `G` and `B`),
  `ln:spectra` and the root loop ending in `ln:root-div` (root spectrum and root multipliers),
  `Visit` (`ln:ratio`, the child step after it, `ln:store`, `ln:leaf`) the paired tree;
  primitive.tex §`app:expanded-key-layout` (storage).
Rust: `src/preparation/mod.rs` (`BitReader`, `unpack`, `unpack_signed`, `shake`,
  `prepare_key_q64`, `prepare_key_q64_into`, `expand_into`, `decode_secret`, `write_public`,
  `write_roots`), `gram_ntt.rs`
  (`bind_lifted`, `gram_coefficients`, `cross_coefficients`), `strict_spectrum.rs` (`evaluate`),
  `strict_tree.rs` (`q64_projections`, `build`, `descend`), `scalar.rs` (`Degree::isigma_scale`).

The public key is not an input: `bind_lifted` computes `h = g/f`. The stored 64-byte hash of the
public key is copied into the expanded key without being recomputed (as in the C library and the
published implementations); that it is the hash of the encoded public key is an assumption on the
key generator (`Math.SignerSetup.hash_ok`), not a check of the expansion.

Composition (this file only wires the pieces together):
* `Spec.Gram.strictCross`   (`h`, `G`, determinant, norm, `B`, every check of Algorithm `alg:expand` from `ln:recover` to `ln:gram`),
* `Spec.Gram.gramA`         (the first `n/2` coefficients of the integer `A = f f* + g g*`),
* `Spec.Spectrum.evaluate` (Gram words by the self-adjoint transform of `A`, the root
  words from `B` on the complex FFT, root admission),
* `Spec.Tree.buildLayout`   (the tree words; with `isigmaScale`, `treeDegree`, `checkDiagonal`,
  `levelPass`, `levels`, `leafWords`, `TreeOut`),
* `Spec.Storage.ExpandedKey` (the record that `Spec.Storage.encode` serializes).

SHAKE256 is a parameter `xof : List ℕ → ℕ → List ℕ` (absorbed message, output length);
`Refine.Prepare.ShakeRefines` is the matching hypothesis on the opaque `preparation.shake`.
The public tables are parameters `Tables` (`Refine` instantiates them with the extracted
`TWIDDLE126` words, the constants of `selfadj_tables.rs` and `PHASE`).
Nothing here imports the extracted code.
-/
import FalconQ64.Spec.KeyDomain
import FalconQ64.Spec.Gram
import FalconQ64.Spec.Spectrum
import FalconQ64.Spec.Tree
import FalconQ64.Spec.Storage

namespace FalconQ64.Spec.Expand

open FalconQ64.Spec

/-! ### Public tables -/

/-- The public tables read by the expansion: the Q126 twiddle table of the complex FFT of `B`
(`Spectrum.Table126`), the constants of the self-adjoint transform of `A`
(`SelfAdjoint.Consts`, `selfadj_tables.rs`) and the Q64 phase words `PHASE` of the tree
(`descend` reads `PHASE[half + j]`). -/
structure Tables where
  twiddle : Spectrum.Table126
  selfadj : SelfAdjoint.Consts
  phase : ℕ → ℤ

/-- `q64_projections` (strict_tree.rs): `words[j] = (source[j] + (1 << 31)) >> 32`
on `i128` (arithmetic shift = floor division). Same as `Cert.Projection.phase64 (P j)`. -/
def phaseOf (projection : ℕ → ℤ) (j : ℕ) : ℤ := (projection j + 2 ^ 31) / 2 ^ 32

/-! ### The expansion (Algorithm `alg:expand` after decoding) -/

/-- Algorithm `alg:expand` after decoding, and the expanded record (Rust `expand_into`
after the argument checks of `prepare_key_q64_into`): `bind_lifted` with the norm check and `cross_coefficients` (together
`strictCross`, which returns the public key `h` and `B`), `gram_coefficients` on the work buffer
of `bind_lifted` (`gramA`), `evaluate` with `None` on a nonzero flag, the tree with `None` on a nonzero flag, then the `Storage.ExpandedKey` record (`h` stored
with `0 ↦ q`, `f` and `F` as signed bytes, roots real parts first, leaf words, node integers).
`hashPub`, `seed` are the stored 64-byte public-key hash (copied) and the 40-byte hash of the
encoded `f` and `g`. -/
def expand (tabs : Tables) (compact : Bool) (f g bigF : List ℤ) (hashPub seed : List ℕ) :
    Option Storage.ExpandedKey :=
  let n := f.length
  match Gram.strictCross f g bigF with
  | none => none
  | some (h, cross) =>
    let A := Gram.gramA n (Gram.bindLifted f g bigF).2.1
    let sp := Spectrum.evaluate tabs.twiddle tabs.selfadj n (Nat.log2 n) (fun i => A.getD i 0)
      (fun i => cross.getD i 0)
    if sp.bad then none
    else
      let tree := Tree.buildLayout tabs.phase compact sp.diagonal
      if tree.bad then none
      else
        some { logn := Nat.log2 n, compact := compact, h := h.map Storage.hStored, f := f,
               bigF := bigF, roots := sp.roots, leaves := tree.leaves,
               nodes := tree.nodes.map (asSigned 128), hashPub := hashPub, seed := seed }

/-! ### Decoding (the decoding step of Algorithm `alg:expand`, Rust `prepare_key_q64_into` and `decode_secret`) -/

/-- The coefficient fields that `decode_secret` reads with `unpack` from a `BitReader`: the
first `n` fields of `bits` bits, least significant bit first (`KeyDomain.field`). -/
def unpackSpec (data : List ℕ) (n bits : ℕ) : List ℕ :=
  (List.range n).map (KeyDomain.field data bits)

/-- `f[i]`, `g[i]` of `decode_secret`: `unpack_signed`, `x - 2 * (x & (1 << (bits - 1)))`, the
two's-complement reading of each field. -/
def signedSpec (data : List ℕ) (n bits : ℕ) : List ℤ :=
  (unpackSpec data n bits).map (KeyDomain.toSigned bits)

/-- `big_f[i]` of `decode_secret`: `big_data[i] as i8`. -/
def signedBytesSpec (data : List ℕ) : List ℤ := data.map (KeyDomain.toSigned 8)

/-- The decoded key: degree, field length, `f`, `g`, `F` (as `decode_secret` reads them) and the
stored hash (the squared norm is `Gram.normSum`, checked inside `strictCross`). -/
structure Decoded where
  n : ℕ
  logn : ℕ
  field : ℕ
  f : List ℤ
  g : List ℤ
  bigF : List ℤ
  hashed : List ℕ
  deriving DecidableEq, Repr

/-- The branch of `prepare_key_q64_into` for a recognised tag (`n`, `logn`, `bits`): the length check,
then the stored hash `raw[1 + 2 field + n..]` (copied, not checked) and the fields. -/
def decodeAt (n logn bits : ℕ) (raw : List ℕ) : Option Decoded :=
  let field := n * bits / 8
  if raw.length ≠ 1 + 2 * field + n + 64 then none
  else
    some { n := n, logn := logn, field := field,
           f := signedSpec (Storage.segment raw 1 field) n bits,
           g := signedSpec (Storage.segment raw (1 + field) field) n bits,
           bigF := signedBytesSpec (Storage.segment raw (1 + 2 * field) n),
           hashed := raw.drop (1 + 2 * field + n) }

/-- The header and length checks of `prepare_key_q64_into(raw, ..)` (mod.rs): tag 89 (n = 512,
6-bit fields) or 90 (n = 1024, 5-bit fields), the length, then the fields (read by
`decode_secret` inside `expand_into`). -/
def decodeInputs (raw : List ℕ) : Option Decoded :=
  match raw.head? with
  | some 89 => decodeAt 512 9 6 raw
  | some 90 => decodeAt 1024 10 5 raw
  | _ => none

/-! ### The whole of `prepare_key_q64` -/

/-- SHAKE256 as a function of the absorbed message and the number of output bytes. -/
abbrev Xof := List ℕ → ℕ → List ℕ

/-- The 40-byte hash of the encoded `f` and `g`, `shake::<40>(&raw[1..1 + 2 field])`
(`expand_into`; Pornin's `expand_skey` stores the same `hashed_fg`). -/
def expansionSeed (xof : Xof) (raw : List ℕ) (field : ℕ) : List ℕ :=
  xof (Storage.segment raw 1 (2 * field)) 40

/-- `prepare_key_q64(raw)` as an expanded record: decode, then `expand`. The code writes the
compact format only (`compact = true` in `Refine.Prepare.prepare_key_q64_spec`); the Spec keeps
the flag as a parameter. -/
def prepare (xof : Xof) (tabs : Tables) (compact : Bool) (raw : List ℕ) :
    Option Storage.ExpandedKey :=
  match decodeInputs raw with
  | none => none
  | some d => expand tabs compact d.f d.g d.bigF d.hashed (expansionSeed xof raw d.field)

end FalconQ64.Spec.Expand
