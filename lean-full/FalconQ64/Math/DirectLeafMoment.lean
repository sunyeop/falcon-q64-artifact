/-
One-step estimates for the earlier certificate. For the two
full-paper grids see `Math/FullLeafMoment.lean`.

SamplerZAC leaf, numerics (moment part): the one-step Rényi moment of a SamplerZAC draw against
the discrete Gaussian.

Python mirrored: `checks/kernels/samplerzac.py::moment_bound` (variant without the cosine refinement of
the first Fourier term: `|θ| ≤ 2h/(1-h)`, which certifies the same region, see `Cert/DirectMoment.lean`)
and the `exhausted` term of `group_deltas`.

Contents.
* `phi_le`, `phi_up`, `phi_down`, `phi_down2`: bounds on `x^n - 1 - n(x-1)`.
* `termF_le`: one cell, `q^n/g^(n-1) - g - n(q-g) ≤ (n-1) max(up, down)` (Python's `up.max(down)`).
* `cellDensity`, `weightEps = 2^-48.01`, `CellApprox`: the hypothesis on the integer endpoints
  (`Math.DirectEndpoint`).
* `LeafDist`: a distribution on `ℤ` that is zero off `m ± 18`, has the 36 noncentral cells within `CellApprox`
  and gives the rest to `m` (the operational kernel `K` with `k > 0`).
* `BoxCert`, `BoxCert.Valid`: the real quantities of `moment_bound` on one box of `(v, d)`.
* `moment_le_of_cert`: for every `(v, c, m)` in the box (`d = |c - m|`),
  `Σ_z q^n/g^(n-1) ≤ 1 + (n-1) L`, `q m ≤ (1+ratio) g m`, `p0 ≤ g m`.
* `exhausted_le`: the `k = 0` distribution (noncentral masses rounded down by less than `2^-20`, center takes
  the rest) gains at most `((ρ + 5·mass)^n - ρ^n)/5`.
* `renyi_of_moment`: `M ≤ 1 + (n-1) L` and `L/(1-L) < u·2^-77` (active factor `u`) give
  `M ≤ exp((n-1) u 2^-77)` and `exp(D_n) - 1 < u·2^-77`.
-/
import FalconQ64.Math.GaussianNormalizer
import FalconQ64.Math.RenyiPath

set_option autoImplicit false

namespace FalconQ64.Math.DirectLeafMoment

open Finset

/-! ### The function `φ(x) = x^n - 1 - n(x-1)` -/

/-- `x^(n+2) - 1 - (n+2)(x-1) ≤ C(n+2,2) (x-1)² max(1,x)^n` for `x ≥ 0`
(recursion `a_{n+1} = x a_n + n (x-1)²`). -/
theorem phi_le (x : ℝ) (hx : 0 ≤ x) : ∀ n : ℕ,
    x ^ (n + 2) - 1 - ((n : ℝ) + 2) * (x - 1) ≤
      ((n : ℝ) + 2) * ((n : ℝ) + 1) / 2 * (x - 1) ^ 2 * max 1 x ^ n
  | 0 => by
    simp only [Nat.cast_zero, zero_add, pow_zero, mul_one]
    nlinarith [sq_nonneg (x - 1)]
  | n + 1 => by
    have ih := phi_le x hx n
    have hM1 : (1 : ℝ) ≤ max 1 x := le_max_left _ _
    have hxM : x ≤ max 1 x := le_max_right _ _
    have hMn : 0 ≤ max 1 x ^ n := pow_nonneg (by linarith) n
    have key : x ^ (n + 1 + 2) - 1 - (((n + 1 : ℕ) : ℝ) + 2) * (x - 1) =
        x * (x ^ (n + 2) - 1 - ((n : ℝ) + 2) * (x - 1)) + ((n : ℝ) + 2) * (x - 1) ^ 2 := by
      push_cast; ring
    rw [key]
    have hC : 0 ≤ ((n : ℝ) + 2) * ((n : ℝ) + 1) / 2 * (x - 1) ^ 2 * max 1 x ^ n := by positivity
    have h1 : x * (x ^ (n + 2) - 1 - ((n : ℝ) + 2) * (x - 1)) ≤
        max 1 x * (((n : ℝ) + 2) * ((n : ℝ) + 1) / 2 * (x - 1) ^ 2 * max 1 x ^ n) :=
      (mul_le_mul_of_nonneg_left ih hx).trans (mul_le_mul_of_nonneg_right hxM hC)
    have h2 : ((n : ℝ) + 2) * (x - 1) ^ 2 ≤ ((n : ℝ) + 2) * (x - 1) ^ 2 * max 1 x ^ (n + 1) :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ hM1)
    have e : (((n + 1 : ℕ) : ℝ) + 2) * (((n + 1 : ℕ) : ℝ) + 1) / 2 * (x - 1) ^ 2 * max 1 x ^ (n + 1) =
        max 1 x * (((n : ℝ) + 2) * ((n : ℝ) + 1) / 2 * (x - 1) ^ 2 * max 1 x ^ n) +
          ((n : ℝ) + 2) * (x - 1) ^ 2 * max 1 x ^ (n + 1) := by
      push_cast; ring
    rw [e]; linarith

/-- `(1+u)^k (1 - k u) ≤ 1` for `u ≥ 0` (via `1 + u ≤ e^u`, `1 - t ≤ e^{-t}`). -/
theorem one_add_pow_mul_le (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (1 + u) ^ k * (1 - k * u) ≤ 1 := by
  have h1 : (1 + u) ^ k ≤ Real.exp (k * u) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp u]) k
  have h2 : 1 - k * u ≤ Real.exp (-(k * u)) := by linarith [Real.add_one_le_exp (-(k * u))]
  by_cases hs : 0 ≤ 1 - k * u
  · calc (1 + u) ^ k * (1 - k * u) ≤ Real.exp (k * u) * Real.exp (-(k * u)) :=
          mul_le_mul h1 h2 hs (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  · replace hs := lt_of_not_ge hs
    have : 0 ≤ (1 + u) ^ k := pow_nonneg (by linarith) k
    nlinarith

/-- Upper side: `0 ≤ u`, `n u < 1` ⇒ `(1+u)^n - 1 - n u ≤ n(n-1)/2 · u²/(1 - n u)`. -/
theorem phi_up (n : ℕ) (hn : 2 ≤ n) {u : ℝ} (hu : 0 ≤ u) (hnu : (n : ℝ) * u < 1) :
    (1 + u) ^ n - 1 - n * u ≤ n * (n - 1) / 2 * u ^ 2 / (1 - n * u) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have h := phi_le (1 + u) (by linarith) k
  rw [max_eq_right (by linarith : (1 : ℝ) ≤ 1 + u)] at h
  have hpos : 0 < 1 - ((k + 2 : ℕ) : ℝ) * u := by linarith
  rw [le_div_iff₀ hpos]
  have hb := one_add_pow_mul_le k hu
  have hk : (1 + u) ^ k * (1 - ((k + 2 : ℕ) : ℝ) * u) ≤ 1 := by
    refine le_trans ?_ hb
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by linarith) k)
    push_cast; nlinarith
  push_cast at h hpos hk ⊢
  have hC : 0 ≤ ((k : ℝ) + 2) * ((k : ℝ) + 1) / 2 * u ^ 2 := by positivity
  have hlhs : (1 + u) ^ (k + 2) - 1 - ((k : ℝ) + 2) * u ≤
      ((k : ℝ) + 2) * ((k : ℝ) + 1) / 2 * u ^ 2 * (1 + u) ^ k := by
    have e : (1 + u - 1) = u := by ring
    rw [e] at h; linarith
  have hlhs0 : 0 ≤ (1 + u) ^ (k + 2) - 1 - ((k : ℝ) + 2) * u ∨
      (1 + u) ^ (k + 2) - 1 - ((k : ℝ) + 2) * u < 0 := le_or_gt _ _
  calc ((1 + u) ^ (k + 2) - 1 - ((k : ℝ) + 2) * u) * (1 - ((k : ℝ) + 2) * u)
      ≤ (((k : ℝ) + 2) * ((k : ℝ) + 1) / 2 * u ^ 2 * (1 + u) ^ k) * (1 - ((k : ℝ) + 2) * u) :=
        mul_le_mul_of_nonneg_right hlhs hpos.le
    _ = ((k : ℝ) + 2) * ((k : ℝ) + 1) / 2 * u ^ 2 * ((1 + u) ^ k * (1 - ((k : ℝ) + 2) * u)) := by ring
    _ ≤ ((k : ℝ) + 2) * ((k : ℝ) + 1) / 2 * u ^ 2 * 1 := mul_le_mul_of_nonneg_left hk hC
    _ = ((k : ℝ) + 2) * ((k : ℝ) + 2 - 1) / 2 * u ^ 2 := by ring

/-- Lower side, chord: `0 ≤ x ≤ 1` ⇒ `x^n - 1 - n(x-1) ≤ (n-1)(1-x)`. -/
theorem phi_down (n : ℕ) (hn : 1 ≤ n) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x ^ n - 1 - n * (x - 1) ≤ (n - 1) * (1 - x) := by
  have := pow_le_of_le_one hx0 hx1 (by omega : n ≠ 0)
  nlinarith

/-- Lower side, second order: `0 ≤ x ≤ 1` ⇒ `x^n - 1 - n(x-1) ≤ n(n-1)/2 (1-x)²`. -/
theorem phi_down2 (n : ℕ) (hn : 2 ≤ n) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x ^ n - 1 - n * (x - 1) ≤ n * (n - 1) / 2 * (1 - x) ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have h := phi_le x hx0 k
  rw [max_eq_left hx1, one_pow, mul_one] at h
  push_cast
  have e : (x - 1) ^ 2 = (1 - x) ^ 2 := by ring
  rw [e] at h
  linarith

/-! ### One term of the moment -/

/-- `g φ(q/g) = q^n/g^(n-1) - g - n(q - g)`. -/
noncomputable def termF (n : ℕ) (g q : ℝ) : ℝ := q ^ n / g ^ (n - 1) - g - n * (q - g)

theorem termF_eq (n : ℕ) (hn : 1 ≤ n) {g q : ℝ} (hg : 0 < g) :
    termF n g q = g * ((q / g) ^ n - 1 - n * (q / g - 1)) := by
  unfold termF
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [div_pow, pow_succ g k]
  field_simp

/-- **One cell** (`moment_bound`'s `up.max(down)`): `q ≤ (1+pos) g`, `n pos < 1`,
`(q-g)²/g ≤ S` when `g ≤ q`, `g - q ≤ err`, `lo ≤ g ≤ hi` give
`termF ≤ (n-1) max(n S/(2(1 - n pos)), min(err, hi, n err²/(2 lo)))`. -/
theorem termF_le (n : ℕ) (hn : 2 ≤ n) {g q lo hi pos err S : ℝ}
    (hg : 0 < g) (hq : 0 ≤ q) (hlo : 0 < lo) (hglo : lo ≤ g) (hghi : g ≤ hi)
    (hpos : q ≤ (1 + pos) * g) (hnp : (n : ℝ) * pos < 1)
    (hS : g ≤ q → (q - g) ^ 2 / g ≤ S) (herr : g - q ≤ err) :
    termF n g q ≤ (n - 1) * max (n * S / (2 * (1 - n * pos)))
      (min (min err hi) (n * err ^ 2 / (2 * lo))) := by
  have hn1 : (1 : ℝ) ≤ n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [termF_eq n (by omega) hg]
  rcases le_or_gt g q with hgq | hqg
  · -- upper side
    set u := q / g - 1 with hu
    have hu0 : 0 ≤ u := by rw [hu, sub_nonneg, le_div_iff₀ hg]; linarith
    have hup : u ≤ pos := by
      rw [hu, sub_le_iff_le_add, div_le_iff₀ hg]; linarith
    have hnu : (n : ℝ) * u ≤ n * pos := mul_le_mul_of_nonneg_left hup (Nat.cast_nonneg n)
    have hqg' : q / g = 1 + u := by rw [hu]; ring
    rw [hqg']
    have hφ := phi_up n hn hu0 (by linarith)
    have hD : 0 < 1 - (n : ℝ) * pos := by linarith
    have hD' : 1 - (n : ℝ) * pos ≤ 1 - n * u := by linarith
    have hgu : g * u ^ 2 ≤ S := by
      have := hS hgq
      have e : (q - g) ^ 2 / g = g * u ^ 2 := by rw [hu]; field_simp
      linarith
    calc g * ((1 + u) ^ n - 1 - n * u) ≤ g * (n * (n - 1) / 2 * u ^ 2 / (1 - n * u)) :=
          mul_le_mul_of_nonneg_left hφ hg.le
      _ ≤ g * (n * (n - 1) / 2 * u ^ 2 / (1 - n * pos)) := by
          apply mul_le_mul_of_nonneg_left _ hg.le
          apply div_le_div_of_nonneg_left (by positivity) hD hD'
      _ = (n - 1) * (n * (g * u ^ 2) / (2 * (1 - n * pos))) := by field_simp
      _ ≤ (n - 1) * (n * S / (2 * (1 - n * pos))) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hgu (Nat.cast_nonneg n)
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
  · -- lower side
    set x := q / g with hx
    have hx0 : 0 ≤ x := div_nonneg hq hg.le
    have hx1 : x ≤ 1 := by rw [hx, div_le_one hg]; exact hqg.le
    have hgx : g * (1 - x) = g - q := by rw [hx]; field_simp
    have hd1 := phi_down n (by omega) hx0 hx1
    have hd2 := phi_down2 n hn hx0 hx1
    have hA : g * (x ^ n - 1 - n * (x - 1)) ≤ (n - 1) * err := by
      calc g * (x ^ n - 1 - n * (x - 1)) ≤ g * ((n - 1) * (1 - x)) := mul_le_mul_of_nonneg_left hd1 hg.le
        _ = (n - 1) * (g - q) := by rw [← hgx]; ring
        _ ≤ (n - 1) * err := mul_le_mul_of_nonneg_left herr (by linarith)
    have hB : g * (x ^ n - 1 - n * (x - 1)) ≤ (n - 1) * hi := by
      calc g * (x ^ n - 1 - n * (x - 1)) ≤ g * ((n - 1) * (1 - x)) := mul_le_mul_of_nonneg_left hd1 hg.le
        _ = (n - 1) * (g - q) := by rw [← hgx]; ring
        _ ≤ (n - 1) * hi := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have hC : g * (x ^ n - 1 - n * (x - 1)) ≤ (n - 1) * (n * err ^ 2 / (2 * lo)) := by
      have hgq0 : 0 ≤ g - q := by linarith
      have hsq : (g - q) ^ 2 ≤ err ^ 2 := pow_le_pow_left₀ hgq0 herr 2
      calc g * (x ^ n - 1 - n * (x - 1)) ≤ g * (n * (n - 1) / 2 * (1 - x) ^ 2) :=
            mul_le_mul_of_nonneg_left hd2 hg.le
        _ = (n - 1) * (n * (g - q) ^ 2 / (2 * g)) := by rw [← hgx]; field_simp
        _ ≤ (n - 1) * (n * err ^ 2 / (2 * lo)) := by
            apply mul_le_mul_of_nonneg_left _ (by linarith)
            calc (n : ℝ) * (g - q) ^ 2 / (2 * g) ≤ n * err ^ 2 / (2 * g) :=
                  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg n))
                    (by positivity)
              _ ≤ n * err ^ 2 / (2 * lo) :=
                  div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have hmin : g * (x ^ n - 1 - n * (x - 1)) ≤ (n - 1) * min (min err hi) (n * err ^ 2 / (2 * lo)) := by
      rw [mul_min_of_nonneg _ _ (by linarith : (0 : ℝ) ≤ n - 1),
        mul_min_of_nonneg _ _ (by linarith : (0 : ℝ) ≤ n - 1)]
      exact le_min (le_min hA hB) hC
    exact hmin.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith))

/-! ### The hypothesis on the cell masses (proved in `Math.DirectEndpoint`) -/

/-- Normalised continuous Gaussian density `v/√(2π) · exp(-v²(z-c)²/2)`. -/
noncomputable def cellDensity (c v : ℝ) (z : ℤ) : ℝ :=
  v / Real.sqrt (2 * Real.pi) * gaussWeight c v z

/-- `ε_W = 2^-48.01` (`samplerzac.py::WEIGHT_EXPONENT_HUNDREDTHS = 4801`). -/
noncomputable def weightEps : ℝ := (2 : ℝ) ^ (-(4801 : ℝ) / 100)

/-- One noncentral cell: `(1-ε) f - 2^-84 ≤ x ≤ (1+ε) f` (`moment_bound`: `pos`, `neg`; only the
negative error needs the grid unit). -/
def CellApprox (c v : ℝ) (z : ℤ) (x : ℝ) : Prop :=
  (1 - weightEps) * cellDensity c v z - 1 / 2 ^ 84 ≤ x ∧ x ≤ (1 + weightEps) * cellDensity c v z

/-- The 37 possible outputs `m ± 18`. -/
def leafSupport (m : ℤ) : Finset ℤ := Finset.Icc (m - 18) (m + 18)

/-- The 36 noncentral cells. -/
def cells (m : ℤ) : Finset ℤ := (leafSupport m).erase m

/-- Cell `k` of arm `b`: `m + k` (`b = false`, the side of the center when `c ≥ m`) or `m - k`. -/
def armZ (m : ℤ) (b : Bool) (k : ℕ) : ℤ := if b then m - k else m + k

/-- A leaf distribution with `k > 0`: nonnegative, zero off `m ± 18`, the 36 noncentral cells within
`CellApprox`, the center takes the rest. -/
structure LeafDist (c v : ℝ) (m : ℤ) (q : ℤ → ℝ) : Prop where
  nonneg : ∀ z, 0 ≤ q z
  support : ∀ z, z ∉ leafSupport m → q z = 0
  centre : q m = 1 - ∑ z ∈ cells m, q z
  approx : ∀ z ∈ cells m, CellApprox c v z (q z)

theorem mem_cells {m z : ℤ} : z ∈ cells m ↔ z ≠ m ∧ m - 18 ≤ z ∧ z ≤ m + 18 := by
  simp [cells, leafSupport]

theorem leafSupport_eq (m : ℤ) : leafSupport m = insert m (cells m) := by
  rw [cells, Finset.insert_erase]
  simp [leafSupport]

theorem m_notMem_cells (m : ℤ) : m ∉ cells m := by simp [cells]

/-- Sum over the 36 cells as two arms of 18. -/
theorem sum_cells (m : ℤ) (F : ℤ → ℝ) :
    ∑ z ∈ cells m, F z = ∑ k ∈ (Icc 1 18 : Finset ℕ), F (armZ m false k) + ∑ k ∈ (Icc 1 18 : Finset ℕ), F (armZ m true k) := by
  have hc : cells m = (Icc 1 18).image (armZ m false) ∪ (Icc 1 18).image (armZ m true) := by
    ext z
    simp only [mem_cells, Finset.mem_union, Finset.mem_image, Finset.mem_Icc, armZ,
      Bool.false_eq_true, ite_false, ite_true]
    constructor
    · rintro ⟨h0, h1, h2⟩
      rcases lt_or_gt_of_ne h0 with h | h
      · right; exact ⟨(m - z).toNat, by omega, by omega⟩
      · left; exact ⟨(z - m).toNat, by omega, by omega⟩
    · rintro (⟨k, ⟨h1, h2⟩, rfl⟩ | ⟨k, ⟨h1, h2⟩, rfl⟩) <;> omega
  have hd : Disjoint ((Icc 1 18).image (armZ m false)) ((Icc 1 18).image (armZ m true)) := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_image, Finset.mem_Icc, armZ, Bool.false_eq_true, ite_false, ite_true]
    rintro z ⟨k, ⟨h1, h2⟩, rfl⟩ ⟨k', ⟨h1', h2'⟩, h⟩
    omega
  rw [hc, Finset.sum_union hd, Finset.sum_image, Finset.sum_image]
  · intro x _ y _ h; simp only [armZ, ite_true] at h; omega
  · intro x _ y _ h; simp only [armZ, Bool.false_eq_true, ite_false] at h; omega

/-! ### The box certificate -/

/-- The real quantities of `moment_bound` on the box `[vl, vh] × [dl, dh]` of reciprocal standard deviations and
center offsets `d = c - m`. Arm `false`: cells `m + k` at distance `k - d`; arm `true`: `m - k` at
distance `k + d`. -/
structure BoxCert where
  vl : ℝ
  vh : ℝ
  dl : ℝ
  dh : ℝ
  hh : ℝ
  th : ℝ
  eps : ℝ
  pos : ℝ
  neg : ℝ
  low : ℝ
  high : ℝ
  hiK : Bool → ℕ → ℝ
  loK : Bool → ℕ → ℝ
  err : Bool → ℕ → ℝ
  cellLoss : Bool → ℕ → ℝ
  tail : Bool → ℝ
  excess : Bool → ℝ
  missing : Bool → ℝ
  modal : ℝ
  p0 : ℝ
  ratio : ℝ
  modalLoss : ℝ
  L : ℝ

namespace BoxCert

/-- `nearest` of `moment_bound`: `dh` (arm `false`), `-dl` (arm `true`). -/
def nr (C : BoxCert) (b : Bool) : ℝ := if b then -C.dl else C.dh

/-- `farthest` of `moment_bound`: `dl` (arm `false`), `-dh` (arm `true`). -/
def fr (C : BoxCert) (b : Bool) : ℝ := if b then -C.dh else C.dl

/-- The inequalities of `moment_bound` (no cosine refinement). -/
structure Valid (n : ℕ) (C : BoxCert) : Prop where
  n2 : 2 ≤ n
  vl0 : 0 < C.vl
  vlh : C.vl ≤ C.vh
  dl0 : 0 ≤ C.dl
  dlh : C.dl ≤ C.dh
  dh1 : C.dh ≤ 1 / 2
  hh : Real.exp (-(2 * Real.pi ^ 2 * (1 / C.vh) ^ 2)) ≤ C.hh
  hh1 : C.hh < 1
  th : 2 * C.hh / (1 - C.hh) ≤ C.th
  th1 : C.th < 1
  eps : weightEps ≤ C.eps
  eps1 : C.eps ≤ 1
  pos : C.th + C.eps + C.th * C.eps ≤ C.pos
  neg : C.th + C.eps ≤ C.neg
  npos : (n : ℝ) * C.pos < 1
  low0 : 0 < C.low
  low : C.low ≤ C.vl / (Real.sqrt (2 * Real.pi) * (1 + C.th))
  high : C.vh / (Real.sqrt (2 * Real.pi) * (1 - C.th)) ≤ C.high
  hiK : ∀ (b : Bool) (k : ℕ), 1 ≤ k → k ≤ 18 →
    C.high * Real.exp (-(C.vl ^ 2 / 2 * ((k : ℝ) - C.nr b) ^ 2)) ≤ C.hiK b k
  loK0 : ∀ (b : Bool) (k : ℕ), 1 ≤ k → k ≤ 18 → 0 < C.loK b k
  loK : ∀ (b : Bool) (k : ℕ), 1 ≤ k → k ≤ 18 →
    C.loK b k ≤ C.low * Real.exp (-(C.vh ^ 2 / 2 * ((k : ℝ) - C.fr b) ^ 2))
  err : ∀ (b : Bool) (k : ℕ), 1 ≤ k → k ≤ 18 → C.hiK b k * C.neg + 1 / 2 ^ 84 ≤ C.err b k
  cellLoss : ∀ (b : Bool) (k : ℕ), 1 ≤ k → k ≤ 18 →
    max (n * (C.hiK b k * C.pos ^ 2) / (2 * (1 - n * C.pos)))
      (min (min (C.err b k) (C.hiK b k)) (n * C.err b k ^ 2 / (2 * C.loK b k))) ≤ C.cellLoss b k
  tail : ∀ b : Bool, C.high * Real.exp (-(C.vl ^ 2 / 2 * (19 - C.nr b) ^ 2)) /
    (1 - Real.exp (-(C.vl ^ 2 / 2 * (39 - 2 * C.nr b)))) ≤ C.tail b
  excess : ∀ b : Bool, ∑ k ∈ (Icc 1 18 : Finset ℕ), C.pos * C.hiK b k ≤ C.excess b
  missing : ∀ b : Bool, ∑ k ∈ (Icc 1 18 : Finset ℕ), min (C.err b k) (C.hiK b k) ≤ C.missing b
  modal : max (C.excess false) (C.missing false + C.tail false) +
    max (C.excess true) (C.missing true + C.tail true) ≤ C.modal
  p00 : 0 < C.p0
  p0 : C.p0 ≤ C.low * Real.exp (-(C.vh ^ 2 / 2 * C.dh ^ 2))
  ratio : C.modal / C.p0 ≤ C.ratio
  nratio : (n : ℝ) * C.ratio < 1
  modalLoss : max (n * (C.modal * C.ratio) / (2 * (1 - n * C.ratio)))
    (min (min C.modal C.high) (n * C.modal ^ 2 / (2 * C.p0))) ≤ C.modalLoss
  total : (∑ k ∈ (Icc 1 18 : Finset ℕ), C.cellLoss false k + ∑ k ∈ (Icc 1 18 : Finset ℕ), C.cellLoss true k) +
    (C.tail false + C.tail true) + C.modalLoss ≤ C.L

end BoxCert

/-! ### Consequences of a valid certificate for one `(v, c, m)` -/

section Point

variable {n : ℕ} {C : BoxCert} (hC : C.Valid n) {c v : ℝ} {m : ℤ}
  (hv : C.vl ≤ v ∧ v ≤ C.vh) (hd : C.dl ≤ c - m ∧ c - m ≤ C.dh)
include hC hv

theorem v_pos : 0 < v := lt_of_lt_of_le hC.vl0 hv.1

omit hv in
theorem th_nonneg (_hv : C.vl ≤ v ∧ v ≤ C.vh) : 0 ≤ C.th := by
  have h0 : 0 ≤ C.hh := (Real.exp_pos _).le.trans hC.hh
  have : 0 ≤ 2 * C.hh / (1 - C.hh) := div_nonneg (by linarith) (by linarith [hC.hh1])
  linarith [hC.th]

/-- Poisson summation (`gaussNorm_bounds_of_leak` at `σ = 1/v`). -/
theorem norm_bounds :
    (1 - C.th) * (Real.sqrt (2 * Real.pi) / v) ≤ gaussNorm c v ∧
      gaussNorm c v ≤ (1 + C.th) * (Real.sqrt (2 * Real.pi) / v) := by
  have v0 := v_pos hC hv
  have hσ : 0 < 1 / v := by positivity
  have hleak : Real.exp (-(2 * Real.pi ^ 2 * (1 / v) ^ 2)) ≤ C.hh := by
    refine le_trans (Real.exp_le_exp.2 ?_) hC.hh
    have h1 : 1 / C.vh ≤ 1 / v := one_div_le_one_div_of_le v0 hv.2
    have h2 : (1 / C.vh) ^ 2 ≤ (1 / v) ^ 2 := pow_le_pow_left₀ (div_nonneg zero_le_one (by linarith [hC.vl0, hC.vlh])) h1 2
    have hp : 0 ≤ 2 * Real.pi ^ 2 := by positivity
    nlinarith
  have h := gaussNorm_bounds_of_leak c (1 / v) C.hh hσ hleak hC.hh1
  rw [one_div_one_div] at h
  have e : Real.sqrt (2 * Real.pi) * (1 / v) = Real.sqrt (2 * Real.pi) / v := by ring
  rw [e] at h
  have hs : 0 ≤ Real.sqrt (2 * Real.pi) / v := by positivity
  constructor
  · exact le_trans (mul_le_mul_of_nonneg_right (by linarith [hC.th]) hs) h.1
  · exact le_trans h.2 (mul_le_mul_of_nonneg_right (by linarith [hC.th]) hs)

theorem norm_pos : 0 < gaussNorm c v := gaussNorm_pos (v_pos hC hv).ne'

/-- `g ≤ v w / (√(2π)(1-θ))`. -/
theorem g_le_w (z : ℤ) :
    discreteGaussian c v z ≤ v / (Real.sqrt (2 * Real.pi) * (1 - C.th)) * gaussWeight c v z := by
  have v0 := v_pos hC hv
  have hZ := (norm_bounds (c := c) hC hv).1
  have hs : 0 < Real.sqrt (2 * Real.pi) := by positivity
  have h1 : 0 < 1 - C.th := by linarith [hC.th1]
  have hw := gaussWeight_pos c v z
  unfold discreteGaussian
  rw [div_le_iff₀ (norm_pos hC hv)]
  calc gaussWeight c v z = v / (Real.sqrt (2 * Real.pi) * (1 - C.th)) * gaussWeight c v z *
        ((1 - C.th) * (Real.sqrt (2 * Real.pi) / v)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hZ (by positivity)

/-- `v w / (√(2π)(1+θ)) ≤ g`. -/
theorem w_le_g (z : ℤ) :
    v / (Real.sqrt (2 * Real.pi) * (1 + C.th)) * gaussWeight c v z ≤ discreteGaussian c v z := by
  have v0 := v_pos hC hv
  have hZ := (norm_bounds (c := c) hC hv).2
  have hs : 0 < Real.sqrt (2 * Real.pi) := by positivity
  have h1 : 0 < 1 + C.th := by linarith [th_nonneg hC hv]
  have hw := gaussWeight_pos c v z
  unfold discreteGaussian
  rw [le_div_iff₀ (norm_pos hC hv)]
  calc v / (Real.sqrt (2 * Real.pi) * (1 + C.th)) * gaussWeight c v z * gaussNorm c v
      ≤ v / (Real.sqrt (2 * Real.pi) * (1 + C.th)) * gaussWeight c v z *
        ((1 + C.th) * (Real.sqrt (2 * Real.pi) / v)) := mul_le_mul_of_nonneg_left hZ (by positivity)
    _ = gaussWeight c v z := by field_simp

theorem f_le_g (z : ℤ) : cellDensity c v z ≤ (1 + C.th) * discreteGaussian c v z := by
  have h := w_le_g (c := c) hC hv z
  have h1 : 0 < 1 + C.th := by linarith [th_nonneg hC hv]
  have hs : 0 < Real.sqrt (2 * Real.pi) := by positivity
  unfold cellDensity
  calc v / Real.sqrt (2 * Real.pi) * gaussWeight c v z =
        (1 + C.th) * (v / (Real.sqrt (2 * Real.pi) * (1 + C.th)) * gaussWeight c v z) := by
          field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h h1.le

theorem g_le_f (z : ℤ) : (1 - C.th) * discreteGaussian c v z ≤ cellDensity c v z := by
  have h := g_le_w (c := c) hC hv z
  have h1 : 0 < 1 - C.th := by linarith [hC.th1]
  have hs : 0 < Real.sqrt (2 * Real.pi) := by positivity
  unfold cellDensity
  calc (1 - C.th) * discreteGaussian c v z ≤
        (1 - C.th) * (v / (Real.sqrt (2 * Real.pi) * (1 - C.th)) * gaussWeight c v z) :=
          mul_le_mul_of_nonneg_left h h1.le
    _ = _ := by field_simp

/-- Upper bound at distance `≥ t`: `g z ≤ high · exp(-(vl²/2) t²)`. -/
theorem g_upper (z : ℤ) (t : ℝ) (ht0 : 0 ≤ t) (ht : t ≤ |(z : ℝ) - c|) :
    discreteGaussian c v z ≤ C.high * Real.exp (-(C.vl ^ 2 / 2 * t ^ 2)) := by
  have v0 := v_pos hC hv
  have hs : 0 < Real.sqrt (2 * Real.pi) := by positivity
  have h1 : 0 < 1 - C.th := by linarith [hC.th1]
  refine (g_le_w hC hv z).trans ?_
  have hw : gaussWeight c v z ≤ Real.exp (-(C.vl ^ 2 / 2 * t ^ 2)) := by
    unfold gaussWeight
    apply Real.exp_le_exp.2
    have ht2 : t ^ 2 ≤ ((z : ℝ) - c) ^ 2 := by
      rw [← sq_abs ((z : ℝ) - c)]; exact pow_le_pow_left₀ ht0 ht 2
    have hv2 : C.vl ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hC.vl0.le hv.1 2
    have := mul_le_mul hv2 ht2 (sq_nonneg t) (sq_nonneg v)
    linarith
  have hvh : v / (Real.sqrt (2 * Real.pi) * (1 - C.th)) ≤ C.high :=
    le_trans (div_le_div_of_nonneg_right hv.2 (by positivity)) hC.high
  exact mul_le_mul hvh hw (gaussWeight_pos c v z).le
    (le_trans (by positivity) hvh)

/-- Lower bound at distance `≤ t`: `low · exp(-(vh²/2) t²) ≤ g z`. -/
theorem g_lower (z : ℤ) (t : ℝ) (ht : |(z : ℝ) - c| ≤ t) :
    C.low * Real.exp (-(C.vh ^ 2 / 2 * t ^ 2)) ≤ discreteGaussian c v z := by
  have v0 := v_pos hC hv
  have hs : 0 < Real.sqrt (2 * Real.pi) := by positivity
  have h1 : 0 < 1 + C.th := by linarith [th_nonneg hC hv]
  refine le_trans ?_ (w_le_g hC hv z)
  have hw : Real.exp (-(C.vh ^ 2 / 2 * t ^ 2)) ≤ gaussWeight c v z := by
    unfold gaussWeight
    apply Real.exp_le_exp.2
    have ht2 : ((z : ℝ) - c) ^ 2 ≤ t ^ 2 := by
      rw [← sq_abs ((z : ℝ) - c)]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
    have hv2 : v ^ 2 ≤ C.vh ^ 2 := pow_le_pow_left₀ v0.le hv.2 2
    have := mul_le_mul hv2 ht2 (sq_nonneg _) (sq_nonneg C.vh)
    linarith
  have hvl : C.low ≤ v / (Real.sqrt (2 * Real.pi) * (1 + C.th)) :=
    le_trans hC.low (div_le_div_of_nonneg_right hv.1 (by positivity))
  exact mul_le_mul hvl hw (Real.exp_pos _).le (le_trans hC.low0.le hvl)

/-- Likelihood ratio of a noncentral cell: `q ≤ (1 + pos) g` (for every center offset). -/
theorem cell_ratio {q : ℤ → ℝ} (hq : LeafDist c v m q) {z : ℤ} (hz : z ∈ cells m) :
    q z ≤ (1 + C.pos) * discreteGaussian c v z := by
  have v0 := v_pos hC hv
  obtain ⟨-, hup⟩ := hq.approx z hz
  have hg0 : 0 < discreteGaussian c v z := discreteGaussian_pos v0.ne' z
  have hf0 : 0 ≤ cellDensity c v z := by
    unfold cellDensity; have := gaussWeight_pos c v z; positivity
  have hfg := f_le_g (c := c) hC hv z
  calc q z ≤ (1 + weightEps) * cellDensity c v z := hup
    _ ≤ (1 + C.eps) * cellDensity c v z := mul_le_mul_of_nonneg_right (by linarith [hC.eps]) hf0
    _ ≤ (1 + C.eps) * ((1 + C.th) * discreteGaussian c v z) :=
        mul_le_mul_of_nonneg_left hfg (by linarith [hC.eps, show 0 < weightEps by unfold weightEps; positivity])
    _ = (1 + (C.th + C.eps + C.th * C.eps)) * discreteGaussian c v z := by ring
    _ ≤ (1 + C.pos) * discreteGaussian c v z := mul_le_mul_of_nonneg_right (by linarith [hC.pos]) hg0.le

omit hv
/-- Distances of the cells: `k - nr ≤ |z - c| ≤ k - fr`, `0 ≤ k - nr`. -/
theorem arm_dist (_hv : C.vl ≤ v ∧ v ≤ C.vh) (hd : C.dl ≤ c - m ∧ c - m ≤ C.dh)
    (b : Bool) (k : ℕ) (hk : 1 ≤ k) :
    0 ≤ (k : ℝ) - C.nr b ∧ (k : ℝ) - C.nr b ≤ |((armZ m b k : ℤ) : ℝ) - c| ∧
      |((armZ m b k : ℤ) : ℝ) - c| ≤ (k : ℝ) - C.fr b := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have := hC.dh1; have := hC.dl0; have := hC.dlh
  cases b
  · simp only [armZ, BoxCert.nr, BoxCert.fr, Bool.false_eq_true, ite_false]
    push_cast
    have e : (m : ℝ) + k - c = k - (c - m) := by ring
    rw [e, abs_of_nonneg (by linarith [hd.2])]
    refine ⟨by linarith, by linarith [hd.2], by linarith [hd.1]⟩
  · simp only [armZ, BoxCert.nr, BoxCert.fr, ite_true]
    push_cast
    have e : (m : ℝ) - k - c = -(k + (c - m)) := by ring
    rw [e, abs_neg, abs_of_nonneg (by linarith [hd.1])]
    refine ⟨by linarith, by linarith [hd.1], by linarith [hd.2]⟩

end Point

/-! ### Cells, tails and the center -/

/-- `(19+i-x)² ≥ (19-x)² + i(39-2x)`: the tail terms decrease geometrically. -/
theorem geo_step (a x : ℝ) (ha : 0 ≤ a) (i : ℕ) :
    Real.exp (-(a * (((19 + i : ℕ) : ℝ) - x) ^ 2)) ≤
      Real.exp (-(a * (19 - x) ^ 2)) * Real.exp (-(a * (39 - 2 * x))) ^ i := by
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have hi : (i : ℝ) ≤ (i : ℝ) * i := by exact_mod_cast Nat.le_mul_self i
  have e : (((19 + i : ℕ) : ℝ) - x) ^ 2 = (19 - x) ^ 2 + i * (39 - 2 * x) + ((i : ℝ) * i - i) := by
    push_cast; ring
  rw [e]
  have : 0 ≤ a * ((i : ℝ) * i - i) := mul_nonneg ha (by linarith)
  nlinarith

section Point2

variable {n : ℕ} {C : BoxCert} (hC : C.Valid n) {c v : ℝ} {m : ℤ}
  (hv : C.vl ≤ v ∧ v ≤ C.vh) (hd : C.dl ≤ c - m ∧ c - m ≤ C.dh)
include hC hv

theorem pos_nonneg (_hd : C.dl ≤ c - m ∧ c - m ≤ C.dh) : 0 ≤ C.pos := by
  have h1 := th_nonneg hC hv
  have h2 : 0 < weightEps := by unfold weightEps; positivity
  have h3 := hC.eps
  have : 0 ≤ C.th * C.eps := mul_nonneg h1 (by linarith)
  linarith [hC.pos]

theorem high_pos (_hd : C.dl ≤ c - m ∧ c - m ≤ C.dh) : 0 < C.high := by
  have hs : 0 < Real.sqrt (2 * Real.pi) := by positivity
  have h1 : 0 < 1 - C.th := by linarith [hC.th1]
  have hV : 0 < C.vh := (v_pos hC hv).trans_le hv.2
  exact (div_pos hV (mul_pos hs h1)).trans_le hC.high

include hd

/-- One noncentral cell: the moment term, and the two sides of the center error. -/
theorem cell_bounds {q : ℤ → ℝ} (hq : LeafDist c v m q) (b : Bool) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 18) :
    termF n (discreteGaussian c v (armZ m b k)) (q (armZ m b k)) ≤ (n - 1) * C.cellLoss b k ∧
      discreteGaussian c v (armZ m b k) - q (armZ m b k) ≤ min (C.err b k) (C.hiK b k) ∧
      q (armZ m b k) - discreteGaussian c v (armZ m b k) ≤ C.pos * C.hiK b k := by
  set z := armZ m b k with hz
  have v0 := v_pos hC hv
  have hzc : z ∈ cells m := by
    rw [mem_cells, hz]
    cases b <;> simp only [armZ, Bool.false_eq_true, ite_false, ite_true] <;> omega
  obtain ⟨hlow, hup⟩ := hq.approx z hzc
  have hq0 := hq.nonneg z
  set g := discreteGaussian c v z with hgdef
  set f := cellDensity c v z with hfdef
  have hg0 : 0 < g := discreteGaussian_pos v0.ne' z
  have hf0 : 0 ≤ f := by
    rw [hfdef]; unfold cellDensity; have := gaussWeight_pos c v z; positivity
  obtain ⟨hd0, hd1, hd2⟩ := arm_dist hC hv hd b k hk1
  have hghi : g ≤ C.hiK b k :=
    (g_upper hC hv z _ hd0 hd1).trans (hC.hiK b k hk1 hk2)
  have hglo : C.loK b k ≤ g := (hC.loK b k hk1 hk2).trans (g_lower hC hv z _ hd2)
  have hth0 := th_nonneg hC hv
  have heps0 : 0 < weightEps := by unfold weightEps; positivity
  have hfg := f_le_g (c := c) hC hv z
  have hgf := g_le_f (c := c) hC hv z
  have hpos0 := pos_nonneg hC hv hd
  have hneg0 : 0 ≤ C.neg := by linarith [hC.neg, hC.eps]
  -- q ≤ (1 + pos) g
  have hqpos : q z ≤ (1 + C.pos) * g := by
    calc q z ≤ (1 + weightEps) * f := hup
      _ ≤ (1 + C.eps) * f := mul_le_mul_of_nonneg_right (by linarith [hC.eps]) hf0
      _ ≤ (1 + C.eps) * ((1 + C.th) * g) := mul_le_mul_of_nonneg_left hfg (by linarith [hC.eps])
      _ = (1 + (C.th + C.eps + C.th * C.eps)) * g := by ring
      _ ≤ (1 + C.pos) * g := mul_le_mul_of_nonneg_right (by linarith [hC.pos]) hg0.le
  -- g - q ≤ err
  have hgq : g - q z ≤ C.err b k := by
    have h1 : (1 - C.eps) * ((1 - C.th) * g) ≤ (1 - weightEps) * f := by
      calc (1 - C.eps) * ((1 - C.th) * g) ≤ (1 - C.eps) * f :=
            mul_le_mul_of_nonneg_left hgf (by linarith [hC.eps1])
        _ ≤ (1 - weightEps) * f := mul_le_mul_of_nonneg_right (by linarith [hC.eps]) hf0
    have h2 : g * (C.th + C.eps) ≤ C.hiK b k * C.neg :=
      mul_le_mul hghi hC.neg (by linarith [hC.eps]) (hg0.le.trans hghi)
    have h3 : 0 ≤ g * (C.th * C.eps) := mul_nonneg hg0.le (mul_nonneg hth0 (by linarith [hC.eps]))
    have e : g - (1 - C.eps) * ((1 - C.th) * g) = g * (C.th + C.eps) - g * (C.th * C.eps) := by ring
    linarith [hC.err b k hk1 hk2]
  refine ⟨?_, ?_, ?_⟩
  · refine (termF_le n hC.n2 (S := C.hiK b k * C.pos ^ 2) hg0 hq0 (hC.loK0 b k hk1 hk2) hglo hghi hqpos hC.npos ?_ hgq).trans ?_
    · intro hle
      have h0 : 0 ≤ q z - g := by linarith
      have h1 : q z - g ≤ C.pos * g := by linarith
      have hsq : (q z - g) ^ 2 ≤ (C.pos * g) ^ 2 := pow_le_pow_left₀ h0 h1 2
      rw [div_le_iff₀ hg0]
      calc (q z - g) ^ 2 ≤ (C.pos * g) ^ 2 := hsq
        _ = C.pos ^ 2 * g * g := by ring
        _ ≤ C.pos ^ 2 * C.hiK b k * g :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hghi (sq_nonneg _)) hg0.le
        _ = C.hiK b k * C.pos ^ 2 * g := by ring
    · have hn1 : (0 : ℝ) ≤ n - 1 := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hC.n2
        linarith
      exact mul_le_mul_of_nonneg_left (hC.cellLoss b k hk1 hk2) hn1
  · exact le_min hgq (by linarith)
  · calc q z - g ≤ C.pos * g := by linarith
      _ ≤ C.pos * C.hiK b k := mul_le_mul_of_nonneg_left hghi hpos0

/-- Arm tails: `Σ_{k ≥ 19} g(arm k) ≤ tail`. -/
theorem arm_tail (b : Bool) (i : ℕ) :
    discreteGaussian c v (armZ m b (19 + i)) ≤
      C.high * Real.exp (-(C.vl ^ 2 / 2 * (19 - C.nr b) ^ 2)) *
        Real.exp (-(C.vl ^ 2 / 2 * (39 - 2 * C.nr b))) ^ i := by
  obtain ⟨hd0, hd1, -⟩ := arm_dist hC hv hd b (19 + i) (by omega)
  refine (g_upper hC hv _ _ hd0 hd1).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (geo_step _ _ (by positivity) i) (high_pos hC hv hd).le

omit hv hd in
theorem nr_le (_hv : C.vl ≤ v ∧ v ≤ C.vh) (_hd : C.dl ≤ c - m ∧ c - m ≤ C.dh)
    (b : Bool) : C.nr b ≤ 1 / 2 := by
  cases b <;> simp only [BoxCert.nr, Bool.false_eq_true, ite_false, ite_true]
  · exact hC.dh1
  · linarith [hC.dl0]

/-- **Omitted mass**: `1 - G(m ± 18) ≤ tail_false + tail_true`. -/
theorem tail_le :
    1 - ∑ z ∈ leafSupport m, discreteGaussian c v z ≤ C.tail false + C.tail true := by
  have v0 := v_pos hC hv
  set g := discreteGaussian c v with hgdef
  have hg : Summable g := discreteGaussian_summable v0.ne'
  have hg0 : ∀ z, 0 ≤ g z := fun z => (discreteGaussian_pos v0.ne' z).le
  set S := leafSupport m with hS
  obtain ⟨T, hT⟩ : ∃ T : ℤ → ℝ, T = fun z => if z ∈ S then 0 else g z := ⟨_, rfl⟩
  have hT0 : ∀ z, 0 ≤ T z := fun z => by
    simp only [hT]; split_ifs
    · exact le_rfl
    · exact hg0 z
  have hTg : ∀ z, T z ≤ g z := fun z => by
    simp only [hT]; split_ifs
    · exact hg0 z
    · exact le_rfl
  have hTs : Summable T := Summable.of_nonneg_of_le hT0 hTg hg
  have hsplit : 1 - ∑ z ∈ S, g z = ∑' z, T z := by
    have h2 : Summable (fun z => if z ∈ S then g z else 0) :=
      summable_of_ne_finset_zero (s := S) (fun z hz => by simp [hz])
    have h1 : ∑' z, (if z ∈ S then g z else 0) = ∑ z ∈ S, g z := by
      rw [tsum_eq_sum (s := S) (fun z hz => by simp [hz])]
      exact Finset.sum_congr rfl fun z hz => by simp [hz]
    have h3 : (1 : ℝ) = ∑' z, ((if z ∈ S then g z else 0) + T z) := by
      rw [← discreteGaussian_tsum (c := c) v0.ne']
      congr 1; funext z
      simp only [hT]; split_ifs <;> simp [hgdef]
    rw [h3, h2.tsum_add hTs, h1]; ring
  rw [hsplit, ← (Equiv.addRight m).tsum_eq T]
  set F : ℤ → ℝ := fun z => T (z + m) with hF
  have hFs : Summable F := hTs.comp_injective (Equiv.addRight m).injective
  have hneg_inj : Function.Injective (fun n : ℕ => -((n : ℤ) + 1)) := fun a b h => by simpa using h
  have hpos_s : Summable (fun n : ℕ => F n) := hFs.comp_injective Nat.cast_injective
  have hneg_s : Summable (fun n : ℕ => F (-(n + 1))) := hFs.comp_injective hneg_inj
  change ∑' z, F z ≤ _
  rw [tsum_of_nat_of_neg_add_one hpos_s hneg_s]
  have hgeo : ∀ b : Bool, ∑' i : ℕ, C.high * Real.exp (-(C.vl ^ 2 / 2 * (19 - C.nr b) ^ 2)) *
        Real.exp (-(C.vl ^ 2 / 2 * (39 - 2 * C.nr b))) ^ i ≤ C.tail b := by
    intro b
    have hr0 : 0 ≤ Real.exp (-(C.vl ^ 2 / 2 * (39 - 2 * C.nr b))) := (Real.exp_pos _).le
    have hr1 : Real.exp (-(C.vl ^ 2 / 2 * (39 - 2 * C.nr b))) < 1 := by
      rw [Real.exp_lt_one_iff, neg_lt_zero]
      have := nr_le hC hv hd b
      have := hC.vl0
      have : 0 < 39 - 2 * C.nr b := by linarith
      positivity
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, ← div_eq_mul_inv]
    exact hC.tail b
  have hsum : ∀ b : Bool, Summable fun i : ℕ => C.high * Real.exp (-(C.vl ^ 2 / 2 * (19 - C.nr b) ^ 2)) *
        Real.exp (-(C.vl ^ 2 / 2 * (39 - 2 * C.nr b))) ^ i := by
    intro b
    have hr0 : 0 ≤ Real.exp (-(C.vl ^ 2 / 2 * (39 - 2 * C.nr b))) := (Real.exp_pos _).le
    have hr1 : Real.exp (-(C.vl ^ 2 / 2 * (39 - 2 * C.nr b))) < 1 := by
      rw [Real.exp_lt_one_iff, neg_lt_zero]
      have := nr_le hC hv hd b
      have := hC.vl0
      have : 0 < 39 - 2 * C.nr b := by linarith
      positivity
    exact (summable_geometric_of_lt_one hr0 hr1).mul_left _
  have hpos : ∑' n : ℕ, F n ≤ C.tail false := by
    rw [← hpos_s.sum_add_tsum_nat_add 19]
    have hz : ∑ i ∈ Finset.range 19, F (i : ℤ) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hi' : (i : ℤ) + m ∈ S := by
        simp only [Finset.mem_range] at hi
        simp only [hS, leafSupport, Finset.mem_Icc]; omega
      simp only [hF, hT, ite_eq_left_of_eq_true _ _ (eq_true hi')]
    rw [hz, zero_add]
    have hs19 : Summable (fun i : ℕ => F ((i + 19 : ℕ) : ℤ)) :=
      (summable_nat_add_iff (f := fun n : ℕ => F (n : ℤ)) 19).2 hpos_s
    refine le_trans (Summable.tsum_le_tsum (fun i => ?_) hs19 (hsum false)) (hgeo false)
    refine (hTg _).trans ?_
    have e : ((i + 19 : ℕ) : ℤ) + m = armZ m false (19 + i) := by
      simp only [armZ, Bool.false_eq_true, ite_false]; push_cast; ring
    rw [e]
    exact arm_tail hC hv hd false i
  have hneg : ∑' n : ℕ, F (-(n + 1)) ≤ C.tail true := by
    rw [← hneg_s.sum_add_tsum_nat_add 18]
    have hz : ∑ i ∈ Finset.range 18, F (-((i : ℤ) + 1)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hi' : -((i : ℤ) + 1) + m ∈ S := by
        simp only [Finset.mem_range] at hi
        simp only [hS, leafSupport, Finset.mem_Icc]; omega
      simp only [hF, hT, ite_eq_left_of_eq_true _ _ (eq_true hi')]
    rw [hz, zero_add]
    have hs18 : Summable (fun i : ℕ => F (-(((i + 18 : ℕ) : ℤ) + 1))) :=
      (summable_nat_add_iff (f := fun n : ℕ => F (-((n : ℤ) + 1))) 18).2 hneg_s
    refine le_trans (Summable.tsum_le_tsum (fun i => ?_) hs18 (hsum true)) (hgeo true)
    refine (hTg _).trans ?_
    have e : -(((i + 18 : ℕ) : ℤ) + 1) + m = armZ m true (19 + i) := by
      simp only [armZ, ite_true]; push_cast; ring
    rw [e]
    exact arm_tail hC hv hd true i
  linarith

/-- **The box theorem.** For every `(v, c, m)` in the box (`d = c - m ∈ [dl, dh]`) and every leaf distribution
`q`: `Σ_z q^n/g^(n-1) ≤ 1 + (n-1) L`; moreover `q m ≤ (1 + ratio) g m` and `p0 ≤ g m`. -/
theorem moment_le_of_cert {q : ℤ → ℝ} (hq : LeafDist c v m q) :
    ∑ z ∈ leafSupport m, q z ^ n / discreteGaussian c v z ^ (n - 1) ≤ 1 + (n - 1) * C.L ∧
      q m ≤ (1 + C.ratio) * discreteGaussian c v m ∧ C.p0 ≤ discreteGaussian c v m := by
  have v0 := v_pos hC hv
  set g := discreteGaussian c v with hgdef
  have hn1 : (0 : ℝ) ≤ n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hC.n2
    linarith
  -- sums over the support
  have hSq : ∑ z ∈ leafSupport m, q z = 1 := by
    rw [leafSupport_eq, Finset.sum_insert (m_notMem_cells m), hq.centre]; ring
  have hSg : ∑ z ∈ leafSupport m, g z = g m + ∑ z ∈ cells m, g z := by
    rw [leafSupport_eq, Finset.sum_insert (m_notMem_cells m)]
  set T := 1 - ∑ z ∈ leafSupport m, g z with hTdef
  have hT := tail_le hC hv hd
  have hT0 : 0 ≤ T := by
    have := sum_discreteGaussian_le_one (c := c) v0.ne' (leafSupport m); linarith
  -- the cells
  have hcell := fun b k (h1 : 1 ≤ k) (h2 : k ≤ 18) => cell_bounds hC hv hd hq b k h1 h2
  have hmem : ∀ k ∈ (Icc 1 18 : Finset ℕ), 1 ≤ k ∧ k ≤ 18 := fun k hk => Finset.mem_Icc.1 hk
  have hcellF : ∑ z ∈ cells m, termF n (g z) (q z) ≤
      (n - 1) * (∑ k ∈ (Icc 1 18 : Finset ℕ), C.cellLoss false k +
        ∑ k ∈ (Icc 1 18 : Finset ℕ), C.cellLoss true k) := by
    rw [sum_cells, mul_add, Finset.mul_sum, Finset.mul_sum]
    exact add_le_add (Finset.sum_le_sum fun k hk => (hcell false k (hmem k hk).1 (hmem k hk).2).1)
      (Finset.sum_le_sum fun k hk => (hcell true k (hmem k hk).1 (hmem k hk).2).1)
  have hmiss : ∑ z ∈ cells m, (g z - q z) ≤ C.missing false + C.missing true := by
    rw [sum_cells]
    exact add_le_add
      ((Finset.sum_le_sum fun k hk => (hcell false k (hmem k hk).1 (hmem k hk).2).2.1).trans
        (hC.missing false))
      ((Finset.sum_le_sum fun k hk => (hcell true k (hmem k hk).1 (hmem k hk).2).2.1).trans
        (hC.missing true))
  have hexc : ∑ z ∈ cells m, (q z - g z) ≤ C.excess false + C.excess true := by
    rw [sum_cells]
    exact add_le_add
      ((Finset.sum_le_sum fun k hk => (hcell false k (hmem k hk).1 (hmem k hk).2).2.2).trans
        (hC.excess false))
      ((Finset.sum_le_sum fun k hk => (hcell true k (hmem k hk).1 (hmem k hk).2).2.2).trans
        (hC.excess true))
  -- the center
  have hcm : q m - g m = T + ∑ z ∈ cells m, (g z - q z) := by
    rw [Finset.sum_sub_distrib, hq.centre, hTdef, hSg]; ring
  have hcm' : g m - q m = ∑ z ∈ cells m, (q z - g z) - T := by
    rw [Finset.sum_sub_distrib, hq.centre, hTdef, hSg]; ring
  have hmodal0 := hC.modal
  have hup : q m - g m ≤ C.modal := by
    have := le_max_right (C.excess false) (C.missing false + C.tail false)
    have := le_max_right (C.excess true) (C.missing true + C.tail true)
    linarith
  have hdown : g m - q m ≤ C.modal := by
    have := le_max_left (C.excess false) (C.missing false + C.tail false)
    have := le_max_left (C.excess true) (C.missing true + C.tail true)
    linarith
  have hgm0 : 0 < g m := discreteGaussian_pos v0.ne' m
  have hmc : |((m : ℤ) : ℝ) - c| = c - m := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith [hd.1, hC.dl0])]
  have hp0 : C.p0 ≤ g m :=
    hC.p0.trans (g_lower hC hv m C.dh (by rw [hmc]; exact hd.2))
  have hhigh : g m ≤ C.high := by
    have := g_upper (c := c) hC hv m 0 le_rfl (abs_nonneg _)
    simpa using this
  have hmodal_le : C.modal ≤ C.ratio * C.p0 := (div_le_iff₀ hC.p00).1 hC.ratio
  have hmodal_nn : 0 ≤ C.modal := by linarith
  have hratio0 : 0 ≤ C.ratio := le_trans (div_nonneg hmodal_nn hC.p00.le) hC.ratio
  have hqm : q m ≤ (1 + C.ratio) * g m := by
    have : C.ratio * C.p0 ≤ C.ratio * g m := mul_le_mul_of_nonneg_left hp0 hratio0
    linarith
  have hcentre : termF n (g m) (q m) ≤ (n - 1) * C.modalLoss := by
    refine (termF_le n hC.n2 (S := C.modal * C.ratio) hgm0 (hq.nonneg m) hC.p00 hp0 hhigh hqm hC.nratio ?_ hdown).trans
      (mul_le_mul_of_nonneg_left hC.modalLoss hn1)
    intro hle
    have h0 : 0 ≤ q m - g m := by linarith
    have hsq : (q m - g m) ^ 2 ≤ C.modal ^ 2 := pow_le_pow_left₀ h0 hup 2
    calc (q m - g m) ^ 2 / g m ≤ C.modal ^ 2 / C.p0 :=
          div_le_div₀ (sq_nonneg _) hsq hC.p00 hp0
      _ = C.modal * (C.modal / C.p0) := by ring
      _ ≤ C.modal * C.ratio := mul_le_mul_of_nonneg_left hC.ratio hmodal_nn
  refine ⟨?_, hqm, hp0⟩
  -- assemble
  have hsplit : ∑ z ∈ leafSupport m, q z ^ n / g z ^ (n - 1) =
      ∑ z ∈ leafSupport m, termF n (g z) (q z) + ∑ z ∈ leafSupport m, g z +
        n * (∑ z ∈ leafSupport m, q z - ∑ z ∈ leafSupport m, g z) := by
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ => by unfold termF; ring
  have hF : ∑ z ∈ leafSupport m, termF n (g z) (q z) =
      termF n (g m) (q m) + ∑ z ∈ cells m, termF n (g z) (q z) := by
    rw [leafSupport_eq, Finset.sum_insert (m_notMem_cells m)]
  rw [hsplit, hF, hSq]
  have hSgT : ∑ z ∈ leafSupport m, g z = 1 - T := by rw [hTdef]; ring
  rw [hSgT]
  have htot := hC.total
  have hTn : (n - 1 : ℝ) * T ≤ (n - 1) * (C.tail false + C.tail true) :=
    mul_le_mul_of_nonneg_left hT hn1
  have e : termF n (g m) (q m) + ∑ z ∈ cells m, termF n (g z) (q z) + (1 - T) + n * (1 - (1 - T)) =
      1 + (termF n (g m) (q m) + ∑ z ∈ cells m, termF n (g z) (q z)) + (n - 1) * T := by ring
  rw [e]
  have hL : (n - 1 : ℝ) * ((∑ k ∈ (Icc 1 18 : Finset ℕ), C.cellLoss false k +
      ∑ k ∈ (Icc 1 18 : Finset ℕ), C.cellLoss true k) + (C.tail false + C.tail true) + C.modalLoss) ≤
      (n - 1) * C.L := mul_le_mul_of_nonneg_left htot hn1
  nlinarith

end Point2

/-! ### Reflection `z ↦ -z` (center below its nearest integer) -/

theorem gaussWeight_neg (c v : ℝ) (z : ℤ) : gaussWeight (-c) v (-z) = gaussWeight c v z := by
  unfold gaussWeight; push_cast; ring_nf

theorem gaussNorm_neg (c v : ℝ) : gaussNorm (-c) v = gaussNorm c v := by
  unfold gaussNorm
  rw [← (Equiv.neg ℤ).tsum_eq (gaussWeight (-c) v)]
  simp only [Equiv.neg_apply, gaussWeight_neg]

theorem discreteGaussian_neg (c v : ℝ) (z : ℤ) :
    discreteGaussian (-c) v (-z) = discreteGaussian c v z := by
  simp only [discreteGaussian, gaussWeight_neg, gaussNorm_neg]

theorem cellDensity_neg (c v : ℝ) (z : ℤ) : cellDensity (-c) v (-z) = cellDensity c v z := by
  simp only [cellDensity, gaussWeight_neg]

theorem sum_cells_neg (m : ℤ) (F : ℤ → ℝ) : ∑ z ∈ cells (-m), F (-z) = ∑ z ∈ cells m, F z := by
  refine Finset.sum_nbij' (fun z => -z) (fun z => -z) ?_ ?_ ?_ ?_ ?_
  · intro z hz; simp only [mem_cells] at hz ⊢; omega
  · intro z hz; simp only [mem_cells] at hz ⊢; omega
  · intro z _; simp
  · intro z _; simp
  · intro z _; rfl

theorem sum_leafSupport_neg (m : ℤ) (F : ℤ → ℝ) :
    ∑ z ∈ leafSupport (-m), F (-z) = ∑ z ∈ leafSupport m, F z := by
  rw [leafSupport_eq, leafSupport_eq, Finset.sum_insert (m_notMem_cells _),
    Finset.sum_insert (m_notMem_cells _), sum_cells_neg, neg_neg]

theorem LeafDist.neg {c v : ℝ} {m : ℤ} {q : ℤ → ℝ} (hq : LeafDist c v m q) :
    LeafDist (-c) v (-m) (fun z => q (-z)) where
  nonneg z := hq.nonneg _
  support z hz := hq.support _ (by simp only [leafSupport, Finset.mem_Icc] at hz ⊢; omega)
  centre := by
    simp only [neg_neg]
    rw [hq.centre, sum_cells_neg m q]
  approx z hz := by
    have hz' : -z ∈ cells m := by simp only [mem_cells] at hz ⊢; omega
    have h := hq.approx _ hz'
    have e := cellDensity_neg c v (-z)
    rw [neg_neg] at e
    unfold CellApprox at h ⊢
    rw [e]; exact h

/-- The box theorem for `|c - m| ∈ [dl, dh]` (both signs of `c - m`). -/
theorem moment_le_of_cert_abs {n : ℕ} {C : BoxCert} (hC : C.Valid n) {c v : ℝ} {m : ℤ}
    (hv : C.vl ≤ v ∧ v ≤ C.vh) (hd : C.dl ≤ |c - m| ∧ |c - m| ≤ C.dh) {q : ℤ → ℝ}
    (hq : LeafDist c v m q) :
    ∑ z ∈ leafSupport m, q z ^ n / discreteGaussian c v z ^ (n - 1) ≤ 1 + (n - 1) * C.L ∧
      q m ≤ (1 + C.ratio) * discreteGaussian c v m ∧ C.p0 ≤ discreteGaussian c v m := by
  rcases le_total 0 (c - m) with h | h
  · rw [abs_of_nonneg h] at hd
    exact moment_le_of_cert hC hv hd hq
  · rw [abs_of_nonpos h] at hd
    have hd' : C.dl ≤ -c - ((-m : ℤ) : ℝ) ∧ -c - ((-m : ℤ) : ℝ) ≤ C.dh := by
      push_cast; constructor <;> linarith [hd.1, hd.2]
    have r := moment_le_of_cert hC hv hd' hq.neg
    simp only [neg_neg, discreteGaussian_neg] at r
    refine ⟨?_, r.2⟩
    have e := sum_leafSupport_neg m (fun z => q z ^ n / discreteGaussian c v z ^ (n - 1))
    have e2 : ∑ z ∈ leafSupport (-m), q (-z) ^ n / discreteGaussian (-c) v z ^ (n - 1) =
        ∑ z ∈ leafSupport (-m), q (-z) ^ n / discreteGaussian c v (-z) ^ (n - 1) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← discreteGaussian_neg c v (-z), neg_neg]
    rw [← e, ← e2]; exact r.1

/-! ### The likelihood moment and the Rényi divergence -/

/-- `likMoment` (real exponent, `tsum`) is the finite sum over the support. -/
theorem likMoment_eq_sum (n : ℕ) (hn : 1 ≤ n) (q g : ℤ → ℝ) (S : Finset ℤ)
    (hS : ∀ z, z ∉ S → q z = 0) (_hq : ∀ z, 0 ≤ q z) (hg : ∀ z, 0 < g z) :
    likMoment (n : ℝ) q g = ∑ z ∈ S, q z ^ n / g z ^ (n - 1) := by
  unfold likMoment
  rw [tsum_eq_sum (s := S) (fun z hz => by
    rw [hS z hz, Real.zero_rpow (by exact_mod_cast (show n ≠ 0 by omega)), zero_mul])]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hgz := hg z
  rw [Real.rpow_natCast, Real.rpow_sub hgz, Real.rpow_one, Real.rpow_natCast]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [pow_succ]
  field_simp
  ring

/-- From `M ≤ 1 + (n-1) L` and `L (2^77 + u) < u` (i.e. `L/(1-L) < u 2^-77`, Python's
`L/(1-L) < u·2^-77` with the active factor `u ∈ (0, 1]`): `M ≤ exp((n-1) u/2^77)` and
`exp(D_n) - 1 < u/2^77`. -/
theorem renyi_of_moment {n : ℕ} (hn : 2 ≤ n) {M L u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) (hM0 : 0 ≤ M)
    (hM : M ≤ 1 + (n - 1) * L) (hL : L * (2 ^ 77 + u) < u) :
    M ≤ Real.exp (((n : ℝ) - 1) * u / 2 ^ 77) ∧
      Real.exp (Real.log M / ((n : ℝ) - 1)) - 1 < u / 2 ^ 77 := by
  have hn1 : (0 : ℝ) < n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hL77 : L ≤ u / 2 ^ 77 := by
    rw [le_div_iff₀ (by positivity)]
    rcases le_or_gt 0 L with h0 | h0
    · nlinarith [mul_nonneg h0 hu0.le]
    · nlinarith
  have hL1 : L < 1 := by
    have : u / 2 ^ 77 < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  constructor
  · calc M ≤ 1 + (n - 1) * L := hM
      _ ≤ Real.exp ((n - 1) * L) := by linarith [Real.add_one_le_exp ((n - 1) * L)]
      _ ≤ Real.exp (((n : ℝ) - 1) * u / 2 ^ 77) := by
          apply Real.exp_le_exp.2
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left hL77 hn1.le
  · rcases hM0.lt_or_eq with hpos | hzero
    swap
    · rw [← hzero, Real.log_zero, zero_div, Real.exp_zero, sub_self]; positivity
    have hD : Real.log M / ((n : ℝ) - 1) ≤ L := by
      rw [div_le_iff₀ hn1]
      calc Real.log M ≤ Real.log (1 + (n - 1) * L) := Real.log_le_log hpos hM
        _ ≤ (n - 1) * L := by
            have : 0 < 1 + (n - 1) * L := lt_of_lt_of_le hpos hM
            linarith [Real.log_le_sub_one_of_pos this]
        _ = L * (n - 1) := by ring
    have hexp : Real.exp L * (1 - L) ≤ 1 := by
      have h1 := Real.add_one_le_exp (-L)
      have h2 : Real.exp L * Real.exp (-L) = 1 := by rw [← Real.exp_add]; simp
      have h3 : 0 < Real.exp L := Real.exp_pos L
      nlinarith
    have h1 : Real.exp (Real.log M / ((n : ℝ) - 1)) ≤ Real.exp L := Real.exp_le_exp.2 hD
    have h2 : Real.exp L ≤ 1 / (1 - L) := by rw [le_div_iff₀ (by linarith)]; exact hexp
    have h3 : 1 / (1 - L) - 1 < u / 2 ^ 77 := by
      rw [div_sub_one (by linarith), div_lt_div_iff₀ (by linarith) (by positivity)]
      nlinarith
    linarith

/-! ### The exhausted state (`group_deltas`' `exhausted`) -/

/-- `ρ = 1 + 2^-36` (`group_deltas`' `ratio`). -/
noncomputable def rho : ℝ := 1 + 1 / 2 ^ 36

/-- `group_deltas`' `mass` with `unit = 2^-20`, `vmin = 56/100`, `vmax = 79/100`. -/
noncomputable def exhaustedMass : ℝ :=
  ∑ i ∈ (Icc 1 18 : Finset ℕ), 2 * min (1 / 2 ^ 20)
    (rho * (79 / 100) / Real.sqrt (2 * Real.pi) *
      Real.exp (-((56 / 100) * ((i : ℝ) - 1 / 2)) ^ 2 / 2) / (1 - 1 / 2 ^ 40))

/-- Geometric-sum form of `x^n - y^n`. -/
theorem geom_mono (n : ℕ) {x y x' y' : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxx : x ≤ x') (hyy : y ≤ y') :
    ∑ i ∈ range n, x ^ i * y ^ (n - 1 - i) ≤ ∑ i ∈ range n, x' ^ i * y' ^ (n - 1 - i) :=
  Finset.sum_le_sum fun i _ =>
    mul_le_mul (pow_le_pow_left₀ hx hxx i) (pow_le_pow_left₀ hy hyy _) (by positivity)
      (pow_nonneg (hx.trans hxx) i)

/-- The center's gain: `g ≥ 1/5`, `0 ≤ r ≤ R`, `0 ≤ D ≤ M` ⇒
`((g r + D)^n - (g r)^n)/g^(n-1) ≤ ((R + 5M)^n - R^n)/5`. -/
theorem centre_gain (n : ℕ) (hn : 1 ≤ n) {g r R D M : ℝ} (hg : 1 / 5 ≤ g) (hr0 : 0 ≤ r) (hrR : r ≤ R)
    (hD0 : 0 ≤ D) (hDM : D ≤ M) :
    (g * r + D) ^ n / g ^ (n - 1) - (g * r) ^ n / g ^ (n - 1) ≤ ((R + 5 * M) ^ n - R ^ n) / 5 := by
  have hg0 : 0 < g := by linarith
  set x := r + D / g with hx
  have hgx : g * r + D = g * x := by rw [hx]; field_simp
  have hgn : ∀ y : ℝ, (g * y) ^ n / g ^ (n - 1) = g * y ^ n := by
    intro y
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [mul_pow, pow_succ]; field_simp
  rw [hgx, hgn, hgn]
  have hDg : D / g ≤ 5 * M := by
    rw [div_le_iff₀ hg0]; nlinarith
  have hxr : x - r = D / g := by rw [hx]; ring
  have e1 : g * x ^ n - g * r ^ n = D * ∑ i ∈ range n, x ^ i * r ^ (n - 1 - i) := by
    rw [← mul_sub, ← geom_sum₂_mul, hxr]; field_simp
  have e2 : ((R + 5 * M) ^ n - R ^ n) / 5 = M * ∑ i ∈ range n, (R + 5 * M) ^ i * R ^ (n - 1 - i) := by
    rw [← geom_sum₂_mul]; ring
  rw [e1, e2]
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hG := geom_mono n hx0 hr0 (show x ≤ R + 5 * M by rw [hx]; linarith) hrR
  have hG0 : 0 ≤ ∑ i ∈ range n, x ^ i * r ^ (n - 1 - i) :=
    Finset.sum_nonneg fun i _ => by positivity
  calc D * ∑ i ∈ range n, x ^ i * r ^ (n - 1 - i) ≤ M * ∑ i ∈ range n, x ^ i * r ^ (n - 1 - i) :=
        mul_le_mul_of_nonneg_right hDM hG0
    _ ≤ _ := mul_le_mul_of_nonneg_left hG (hD0.trans hDM)

theorem weightEps_le : weightEps ≤ 1 / 2 ^ 36 := by
  unfold weightEps
  rw [show (1 : ℝ) / 2 ^ 36 = (2 : ℝ) ^ (-(36 : ℝ)) by
    rw [Real.rpow_neg (by norm_num), one_div]; norm_cast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)

/-- Mass moved to the center in the exhausted state: at most `exhaustedMass`. -/
theorem moved_le {c v : ℝ} {m : ℤ} (hv : 56 / 100 ≤ v ∧ v ≤ 79 / 100) (hcm : |c - m| ≤ 1 / 2)
    {q q' : ℤ → ℝ} (hq : LeafDist c v m q) (hq'0 : ∀ z, 0 ≤ q' z)
    (hq'le : ∀ z ∈ cells m, q' z ≤ q z ∧ q z - q' z ≤ 1 / 2 ^ 20) :
    ∑ z ∈ cells m, (q z - q' z) ≤ exhaustedMass := by
  have hcell : ∀ (b : Bool) (i : ℕ), 1 ≤ i → i ≤ 18 →
      q (armZ m b i) - q' (armZ m b i) ≤ min (1 / 2 ^ 20)
        (rho * (79 / 100) / Real.sqrt (2 * Real.pi) *
          Real.exp (-((56 / 100) * ((i : ℝ) - 1 / 2)) ^ 2 / 2) / (1 - 1 / 2 ^ 40)) := by
    intro b i h1 h2
    have hz : armZ m b i ∈ cells m := by
      rw [mem_cells]; cases b <;> simp only [armZ, Bool.false_eq_true, ite_false, ite_true] <;> omega
    obtain ⟨hle, hunit⟩ := hq'le _ hz
    obtain ⟨-, hup⟩ := hq.approx _ hz
    refine le_min hunit ?_
    have hqq : q (armZ m b i) - q' (armZ m b i) ≤ q (armZ m b i) := by linarith [hq'0 (armZ m b i)]
    refine hqq.trans (hup.trans ?_)
    -- (1+ε) f ≤ ρ · vmax/√(2π) · exp(-(vmin (i-1/2))²/2) / (1 - 2^-40)
    have hs : 0 < Real.sqrt (2 * Real.pi) := by positivity
    have hi : (1 : ℝ) ≤ i := by exact_mod_cast h1
    have hdist : (i : ℝ) - 1 / 2 ≤ |((armZ m b i : ℤ) : ℝ) - c| := by
      have hcm' := abs_le.1 hcm
      cases b
      · simp only [armZ, Bool.false_eq_true, ite_false]; push_cast
        rw [show (m : ℝ) + i - c = i - (c - m) by ring]
        exact (by linarith [hcm'.2] : (i : ℝ) - 1 / 2 ≤ i - (c - m)).trans (le_abs_self _)
      · simp only [armZ, ite_true]; push_cast
        rw [show (m : ℝ) - i - c = -(i + (c - m)) by ring, abs_neg]
        exact (by linarith [hcm'.1] : (i : ℝ) - 1 / 2 ≤ i + (c - m)).trans (le_abs_self _)
    have hw : gaussWeight c v (armZ m b i) ≤ Real.exp (-((56 / 100) * ((i : ℝ) - 1 / 2)) ^ 2 / 2) := by
      unfold gaussWeight
      apply Real.exp_le_exp.2
      have h0 : (0 : ℝ) ≤ (i : ℝ) - 1 / 2 := by linarith
      have hd2 : ((i : ℝ) - 1 / 2) ^ 2 ≤ (((armZ m b i : ℤ) : ℝ) - c) ^ 2 := by
        rw [← sq_abs (((armZ m b i : ℤ) : ℝ) - c)]; exact pow_le_pow_left₀ h0 hdist 2
      have hv2 : (56 / 100 : ℝ) ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ (by norm_num) hv.1 2
      have := mul_le_mul hv2 hd2 (sq_nonneg _) (sq_nonneg v)
      rw [mul_pow]; linarith
    have hf : cellDensity c v (armZ m b i) ≤ (79 / 100) / Real.sqrt (2 * Real.pi) *
        Real.exp (-((56 / 100) * ((i : ℝ) - 1 / 2)) ^ 2 / 2) := by
      unfold cellDensity
      exact mul_le_mul (div_le_div_of_nonneg_right hv.2 hs.le) hw (gaussWeight_pos _ _ _).le
        (by positivity)
    have he := weightEps_le
    have hr : (1 + weightEps) ≤ rho / (1 - 1 / 2 ^ 40) := by
      rw [le_div_iff₀ (by norm_num)]; unfold rho; nlinarith
    have hf0 : 0 ≤ cellDensity c v (armZ m b i) := by
      unfold cellDensity
      exact mul_nonneg (div_nonneg (by linarith [hv.1]) (Real.sqrt_nonneg _)) (gaussWeight_pos c v _).le
    calc (1 + weightEps) * cellDensity c v (armZ m b i)
        ≤ rho / (1 - 1 / 2 ^ 40) * ((79 / 100) / Real.sqrt (2 * Real.pi) *
            Real.exp (-((56 / 100) * ((i : ℝ) - 1 / 2)) ^ 2 / 2)) :=
          mul_le_mul hr hf hf0 (by unfold rho; positivity)
      _ = _ := by ring
  rw [sum_cells, exhaustedMass, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hi
  have := hcell false i h1 h2
  have := hcell true i h1 h2
  linarith

/-- **Exhausted state**: noncentral masses rounded down by less than `2^-20` (`hi/2^20`), the center
takes the rest. With `q m ≤ ρ g m` and `g m ≥ 1/5` (from the box certificate), the moment grows by at
most `((ρ + 5·mass)^n - ρ^n)/5`. -/
theorem exhausted_le (n : ℕ) (hn : 1 ≤ n) {c v : ℝ} {m : ℤ} (hv : 56 / 100 ≤ v ∧ v ≤ 79 / 100)
    (hcm : |c - m| ≤ 1 / 2) {q q' : ℤ → ℝ} (hq : LeafDist c v m q) (hq'0 : ∀ z, 0 ≤ q' z)
    (hq'c : q' m = 1 - ∑ z ∈ cells m, q' z)
    (hq'le : ∀ z ∈ cells m, q' z ≤ q z ∧ q z - q' z ≤ 1 / 2 ^ 20)
    (hratio : q m ≤ rho * discreteGaussian c v m) (hgm : 1 / 5 ≤ discreteGaussian c v m) :
    ∑ z ∈ leafSupport m, q' z ^ n / discreteGaussian c v z ^ (n - 1) ≤
      ∑ z ∈ leafSupport m, q z ^ n / discreteGaussian c v z ^ (n - 1) +
        ((rho + 5 * exhaustedMass) ^ n - rho ^ n) / 5 := by
  set g := discreteGaussian c v with hgdef
  have hgm0 : 0 < g m := by linarith
  have hD := moved_le hv hcm hq hq'0 hq'le
  have hD0 : 0 ≤ ∑ z ∈ cells m, (q z - q' z) :=
    Finset.sum_nonneg fun z hz => by linarith [(hq'le z hz).1]
  have hq'm : q' m = q m + ∑ z ∈ cells m, (q z - q' z) := by
    rw [hq'c, hq.centre, Finset.sum_sub_distrib]; ring
  have hcellsum : ∑ z ∈ cells m, q' z ^ n / g z ^ (n - 1) ≤ ∑ z ∈ cells m, q z ^ n / g z ^ (n - 1) := by
    refine Finset.sum_le_sum fun z hz => ?_
    have hgz : 0 < g z := by
      rw [hgdef]; exact discreteGaussian_pos (by linarith [hv.1] : v ≠ 0) z
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (hq'0 z) (hq'le z hz).1 n) (by positivity)
  have hr0 : 0 ≤ q m / g m := div_nonneg (hq.nonneg m) hgm0.le
  have hrR : q m / g m ≤ rho := by rw [div_le_iff₀ hgm0]; linarith
  have hgain := centre_gain n hn hgm hr0 hrR hD0 hD
  have e : g m * (q m / g m) = q m := by field_simp
  rw [e, ← hq'm] at hgain
  rw [leafSupport_eq, Finset.sum_insert (m_notMem_cells m), Finset.sum_insert (m_notMem_cells m)]
  linarith

end FalconQ64.Math.DirectLeafMoment
