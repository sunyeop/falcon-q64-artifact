/- The exact key conditions for expansion. The short squared norm S is integral;
T is the real reciprocal spectral mean. Neither condition relies on the generator used.
Encoding and modular invertibility are expressed separately; the public key is computed from
the private key (`publicKey`), not given. -/
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace FalconQ64.Spec.KeyDomain

open Complex

/-- The Falcon modulus. -/
def q : ℕ := 12289

/-- `S_* = 16822` (implementation.tex). -/
def Sstar : ℕ := 16822

/-- Upper bound on the reciprocal spectral mean used by the expansion theorem. -/
def Tstar : ℕ := 16823

/-- Coefficient vectors of `R_n = ℤ[X]/(X^n+1)` (or of `R[X]/(X^n+1)`). -/
abbrev Poly (n : ℕ) := Fin n → ℤ

/-! ### Ring operations of `R[X]/(X^n+1)` -/

/-- Negacyclic product: `(ab)_k = Σ_{i+j=k} a_i b_j − Σ_{i+j=k+n} a_i b_j`. -/
def negMul {R : Type*} [CommRing R] {n : ℕ} (a b : Fin n → R) : Fin n → R := fun k =>
  ∑ i : Fin n, ∑ j : Fin n,
    if i.val + j.val = k.val then a i * b j
    else if i.val + j.val = k.val + n then -(a i * b j) else 0

/-- Hermitian adjoint `a*(X) = a(X⁻¹)`: `a*_0 = a_0`, `a*_k = −a_{n−k}` for `k > 0`. -/
def adj {R : Type*} [Ring R] {n : ℕ} (a : Fin n → R) : Fin n → R := fun k =>
  if hk : k.val = 0 then a k
  else -a ⟨n - k.val, Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)
    (Nat.pos_of_ne_zero hk)⟩

/-- The constant polynomial `q`. -/
def qConst (n : ℕ) : Poly n := fun k => if k.val = 0 then (q : ℤ) else 0

/-- Squared Euclidean norm of the coefficient vector. -/
def sqNorm {n : ℕ} (a : Poly n) : ℤ := ∑ i : Fin n, a i ^ 2

/-- The off-diagonal Gram polynomial `B = F f* + G g*` (the shared name;
`Math.Gram`'s `crossPoly_ofFin` and the spectra of `Math.Spectrum` refer to it). -/
def crossPoly {n : ℕ} (f g F G : Poly n) : Poly n := negMul F (adj f) + negMul G (adj g)

/-! ### Complex Fourier evaluation (paper's `a_j`, `S`, `T`) -/

/-- `ζ_j = exp(iπ(2j+1)/n)`. For `j < n/2` this picks one root of `X^n+1` from each
conjugate pair (the one in the upper half plane). -/
noncomputable def zeta (n j : ℕ) : ℂ :=
  Complex.exp (((Real.pi * (2 * j + 1) / n : ℝ) : ℂ) * Complex.I)

/-- Evaluation of a coefficient vector at a complex point. -/
noncomputable def eval {n : ℕ} (a : Poly n) (z : ℂ) : ℂ :=
  ∑ i : Fin n, (a i : ℂ) * z ^ (i : ℕ)

/-- Root Gram diagonal `a_j = |f(ζ_j)|² + |g(ζ_j)|²`. -/
noncomputable def diag (n : ℕ) (f g : Poly n) (j : ℕ) : ℝ :=
  Complex.normSq (eval f (zeta n j)) + Complex.normSq (eval g (zeta n j))

/-- `S = N⁻¹ Σ_j a_j`, `N = n/2`. -/
noncomputable def Smean (n : ℕ) (f g : Poly n) : ℝ :=
  (1 / ((n / 2 : ℕ) : ℝ)) * ∑ j : Fin (n / 2), diag n f g j

/-- `T = N⁻¹ Σ_j q²/a_j`, `N = n/2`.  (Lean's `x/0 = 0` is harmless: under `KeyCond`
every `a_j > 0`, `Math.KeyCondition.diag_pos`.) -/
noncomputable def Tmean (n : ℕ) (f g : Poly n) : ℝ :=
  (1 / ((n / 2 : ℕ) : ℝ)) * ∑ j : Fin (n / 2), (q : ℝ) ^ 2 / diag n f g j

/-! ### The key condition (exact arithmetic) -/

/-- Paper eqs. `prep-input` and `prep-means` without the invertibility of `f` mod `q`
(which is `FUnit`), in exact arithmetic, with the Theorem `thm:admission` thresholds
`S ≤ 16822`, `T ≤ 16823`.  `S ≤ S_*` is stated on the coefficients (as Rust tests it,
`norm > 16822`); `Math.KeyCondition.Smean_eq` (Parseval) gives the Fourier form. -/
structure KeyCond (n : ℕ) (f g F G : Poly n) : Prop where
  deg : n = 512 ∨ n = 1024
  ntru : negMul f G - negMul g F = qConst n
  F_small : ∀ i, |F i| ≤ 127
  G_small : ∀ i, |G i| ≤ 127
  norm_le : sqNorm f + sqNorm g ≤ (Sstar : ℤ)
  T_le : Tmean n f g ≤ (Tstar : ℝ)

/-! ### Modular NTT (public-key slots) -/

/-- `bitRev bits j`: the low `bits` bits of `j` reversed (bit 0 of `j` becomes bit `bits−1`).
The single shared bit reversal of key expansion: `slotExp` (`Math.Gram`) and `twiddleNum` use it;
`bitrev10` (the Rust loop `k = (k << 1) | ((i >> bit) & 1)` of gram_ntt.rs) is bridged to
`bitRev 10` by `bitrev10_eq`. -/
def bitRev : ℕ → ℕ → ℕ
  | 0, _ => 0
  | b + 1, j => (j % 2) * 2 ^ b + bitRev b (j / 2)

/-- `log₂ n` (9 or 10). -/
def logn (n : ℕ) : ℕ := Nat.log2 n

/-- `ψ_n = 7^(1024/n) mod q`, a primitive `2n`-th root of unity (7 has order 2048). -/
def psi (n : ℕ) : ZMod 12289 := 7 ^ (1024 / n)

/-- NTT slot `i`: evaluation at `ψ_n^(2·bitRev(log n, i)+1)`, the order of `lifted_forward`
reduced mod q and of the public key. -/
def nttSlot (n : ℕ) (a : Fin n → ZMod 12289) (i : Fin n) : ZMod 12289 :=
  ∑ k : Fin n, a k * psi n ^ ((k : ℕ) * (2 * bitRev (logn n) i + 1))

/-- Reduction of an integer polynomial mod q. -/
def castQ {n : ℕ} (a : Poly n) : Fin n → ZMod 12289 := fun k => (a k : ZMod 12289)

/-- `f` is invertible modulo `q`: no NTT slot of `f` vanishes (equivalently, since `X^n+1`
splits mod q). This is the modular check of `bind_lifted` (its zero-slot flag, gram_ntt.rs). -/
def FUnit (n : ℕ) (f : Poly n) : Prop := ∀ i, nttSlot n (castQ f) i ≠ 0

/-- The public key `h = g/f mod q` in NTT form (canonical residues), which `bind_lifted`
computes from the private key (Rust `public`, gram_ntt.rs). -/
def publicKey (n : ℕ) (f g : Poly n) : Fin n → ℕ :=
  fun i => (nttSlot n (castQ g) i * (nttSlot n (castQ f) i)⁻¹).val

/-- `h` is the public key of `(f, g)` in NTT form: canonical residues, `f̂_i ≠ 0` for all slots
(`FUnit`) and `f̂_i h_i = ĝ_i`. Since 2026-12-05 the expansion takes no public key; the code
computes it (`bind_lifted`). `Matching` determines `h` (`Math.Gram.matching_eq_publicKey`:
`h = publicKey n f g`; `Math.Gram.matching_publicKey`: `FUnit` gives
`Matching n f g (publicKey n f g)`). -/
structure Matching (n : ℕ) (f g : Poly n) (h : Fin n → ℕ) : Prop where
  canonical : ∀ i, h i < q
  f_unit : ∀ i, nttSlot n (castQ f) i ≠ 0
  binds : ∀ i, nttSlot n (castQ f) i * (h i : ZMod 12289) = nttSlot n (castQ g) i

/-! ### Encoding (the decoding in `prepare_key_q64_into`) -/

/-- Bit `k` of a little-endian byte string (bytes are naturals `< 256`). -/
def bitAt (data : List ℕ) (k : ℕ) : ℕ := data.getD (k / 8) 0 / 2 ^ (k % 8) % 2

/-- The `i`-th `bits`-bit field, least significant bit first (`unpack` on a `BitReader`, mod.rs). -/
def field (data : List ℕ) (bits i : ℕ) : ℕ :=
  ∑ b ∈ Finset.range bits, bitAt data (i * bits + b) * 2 ^ b

/-- Two's-complement reading of a `bits`-bit field (`signed`, `signed_bytes`). -/
def toSigned (bits w : ℕ) : ℤ := if w < 2 ^ (bits - 1) then (w : ℤ) else (w : ℤ) - 2 ^ bits

/-- Standard deviation of `f`, `g` fields: 6 bits at degree 512, 5 bits at degree 1024. -/
def secretBits (n : ℕ) : ℕ := if n = 512 then 6 else 5

/-- Byte length of one of the `f`, `g` fields. -/
def fieldLen (n : ℕ) : ℕ := n * secretBits n / 8

/-- `raw` is a byte string that the decoding of `prepare_key_q64_into` (with `decode_secret`) accepts and that decodes to `f, g, F`. Its last
64 bytes (`storedHash`, the hash of the public key) are copied into the expanded key and not
checked. -/
structure Encoded (n : ℕ) (raw : List ℕ) (f g F : Poly n) : Prop where
  deg : n = 512 ∨ n = 1024
  raw_bytes : ∀ x ∈ raw, x < 256
  raw_tag : raw.head? = some (80 + logn n)
  raw_len : raw.length = 1 + 2 * fieldLen n + n + 64
  f_dec : ∀ i : Fin n, f i = toSigned (secretBits n) (field (raw.drop 1) (secretBits n) i)
  g_dec : ∀ i : Fin n,
    g i = toSigned (secretBits n) (field (raw.drop (1 + fieldLen n)) (secretBits n) i)
  F_dec : ∀ i : Fin n, F i = toSigned 8 (raw.getD (1 + 2 * fieldLen n + i) 0)

/-- The stored hash of the public key: the last 64 bytes of the encoded private key. -/
def storedHash (n : ℕ) (raw : List ℕ) : List ℕ := raw.drop (1 + 2 * fieldLen n + n)

/-! ### Encoding of the public key

The public-key encoding whose SHAKE256 hash the key generator stores in the encoded private key
(the 14-bit NTT-domain packing). The expansion copies the stored hash without recomputing it;
the signing theorems assume `storedHash = SHAKE256(encodePublic h)` (`Math.SignerSetup.hash_ok`). -/

/-- The inner loop of the encoder: while `count >= 8`, append
`reservoir as u8`, `reservoir >>= 8`, `count -= 8`. -/
def flushPublic (out : List ℕ) (reservoir count : ℕ) : List ℕ × ℕ × ℕ :=
  if 8 ≤ count then flushPublic (out ++ [reservoir % 256]) (reservoir / 256) (count - 8)
  else (out, reservoir, count)
termination_by count
decreasing_by omega

/-- A word `x` of the outer loop of the encoder:
`reservoir |= u32::from(x) << count` (a `u32` shift), `count += 14`, then the inner loop. The
state is `(out, reservoir, count)`. -/
def publicStep (st : List ℕ × ℕ × ℕ) (x : ℕ) : List ℕ × ℕ × ℕ :=
  flushPublic st.1 (st.2.1 ||| x * 2 ^ st.2.2 % 2 ^ 32) (st.2.2 + 14)

/-- The encoded public key of degree `2^logn`: the header byte `logn as u8` followed by
the 14-bit words of `public`, packed little-endian (the generator's NTT-domain public key
encoding). -/
def encodePublic (logn : ℕ) (pub : List ℕ) : List ℕ :=
  (pub.foldl publicStep ([logn % 256], 0, 0)).1

end FalconQ64.Spec.KeyDomain
