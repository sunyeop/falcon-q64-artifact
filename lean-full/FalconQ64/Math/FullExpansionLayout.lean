/-
A radix-two pairing for the two simultaneous generator transforms.
The stage with d slots per input lane consumes pairs at distance d,
and writes adjacent outputs. Both address maps are permutations.
-/
import FalconQ64.Math.FullExpansionMetric

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.FFT
noncomputable section

open Q32 (Perm)

variable {m d : ℕ}

def bit (b : Bool) : ℕ := if b then 0 else 1
def side (j : ℕ) : Bool := decide (j % 2 = 0)
def lane (d j : ℕ) : ℕ := j / 2 / d
def slot (d j : ℕ) : ℕ := j / 2 % d

private theorem bit_lt (b : Bool) : bit b < 2 := by cases b <;> decide

private theorem bit_inj : Function.Injective bit := by
  intro a b h
  cases a <;> cases b <;> first | rfl | cases h

private theorem side_mod (j : ℕ) : bit (side j) = j % 2 := by
  simp only [bit, side, decide_eq_true_eq]
  split <;> omega

def index (d j : ℕ) (b : Bool) := slot d j + d * (2 * lane d j + bit b)

theorem slot_lt (hd : 0 < d) (j : ℕ) : slot d j < d := Nat.mod_lt _ hd

theorem index_lt (hd : 0 < d) (hk : 2 * d ∣ m) (j : Fin m) (b : Bool) :
    index d j b < m := by
  obtain ⟨k, hk⟩ := hk
  have h : lane d j < k := by
    rw [lane, Nat.div_lt_iff_lt_mul hd, Nat.div_lt_iff_lt_mul (by decide)]
    exact j.isLt.trans_eq (by rw [hk]; ring)
  have hb : 2 * lane d j + bit b + 1 ≤ 2 * k := by have := bit_lt b; omega
  calc
    _ < d + d * (2 * lane d j + bit b) := Nat.add_lt_add_right (slot_lt hd _) _
    _ = d * (2 * lane d j + bit b + 1) := by ring
    _ ≤ d * (2 * k) := Nat.mul_le_mul_left _ hb
    _ = m := by rw [hk]; ring

theorem div_index (hd : 0 < d) (j : ℕ) (b : Bool) :
    index d j b / d = 2 * lane d j + bit b := by
  rw [index, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt (slot_lt hd _), zero_add]

theorem mod_index (hd : 0 < d) (j : ℕ) (b : Bool) :
    index d j b % d = slot d j := by
  rw [index, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (slot_lt hd _)]

theorem lane_slot (d j : ℕ) : slot d j + d * lane d j = j / 2 := Nat.mod_add_div _ _

def wire (hd : 0 < d) (hk : 2 * d ∣ m) (p : Fin m × Bool) : Fin m × Bool :=
  (⟨index d p.1 p.2, index_lt hd hk p.1 p.2⟩, side p.1)

theorem wire_injective (hd : 0 < d) (hk : 2 * d ∣ m) : Function.Injective (wire hd hk) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  have hv : index d i a = index d j b := congrArg (fun p => p.1.val) h
  have hs : side i = side j := congrArg Prod.snd h
  have hm := congrArg (fun x => x % d) hv
  have hq := congrArg (fun x => x / d) hv
  simp only [div_index hd] at hq
  simp only [mod_index hd] at hm
  have ha := bit_lt a
  have hb := bit_lt b
  have he : lane d i = lane d j := by omega
  have hf : i.val / 2 = j.val / 2 := by rw [← lane_slot d, ← lane_slot d j, he, hm]
  have hr : i.val % 2 = j.val % 2 := by rw [← side_mod, ← side_mod j, hs]
  exact Prod.ext (Fin.ext (by dsimp; omega)) (bit_inj (by dsimp; omega))

/-- The same address formula gives the input and output permutations. -/
def place (hd : 0 < d) (hk : 2 * d ∣ m) : Perm m :=
  Equiv.ofBijective (wire hd hk)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨wire_injective hd hk, rfl⟩)

@[simp] theorem place_val (hd : 0 < d) (hk : 2 * d ∣ m) (j : Fin m) (b : Bool) :
    (place hd hk (j, b)).1.val = index d j b := rfl

@[simp] theorem place_side (hd : 0 < d) (hk : 2 * d ∣ m) (j : Fin m) (b : Bool) :
    (place hd hk (j, b)).2 = side j := rfl

private theorem out_index (d j : ℕ) (b : Bool) :
    index 1 j b = 2 * slot d j + bit b + 2 * d * lane d j := by
  have h : index 1 j b = 2 * (j / 2) + bit b := by simp [index, lane, slot, Nat.mod_one]
  rw [h, ← lane_slot d j]
  ring

theorem div_out (hd : 0 < d) (j : ℕ) (b : Bool) :
    index 1 j b / (2 * d) = lane d j := by
  have h : 2 * slot d j + bit b < 2 * d := by have := slot_lt hd j; have := bit_lt b; omega
  rw [out_index d, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h, zero_add]

theorem mod_out (hd : 0 < d) (j : ℕ) (b : Bool) :
    index 1 j b % (2 * d) = 2 * slot d j + bit b := by
  have h : 2 * slot d j + bit b < 2 * d := by have := slot_lt hd j; have := bit_lt b; omega
  rw [out_index d, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]

theorem divides {k L : ℕ} (hm : m = 2 ^ L) (hk : k < L) : 2 * 2 ^ k ∣ m := by
  rw [hm, ← pow_succ']
  exact pow_dvd_pow _ hk

def inputs {k L : ℕ} (hm : m = 2 ^ L) (hk : k < L) : Perm m :=
  place (by positivity) (divides hm hk)

def outputs {L : ℕ} (hm : m = 2 ^ L) (hl : 0 < L) : Perm m :=
  place (d := 1) (by decide) (by simpa using divides hm hl)

end
end FalconQ64.Math.FullExpansion.FFT
