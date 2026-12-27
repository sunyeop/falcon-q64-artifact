/-
The public string used at registration. The reservoir-based encoder in
KeyDomain emits one header byte and the n little-endian 14-bit residues.
Every output byte and every residue can be recovered from the string.
-/
import FalconQ64.Math.FullExpansionEncoding

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Public

open FalconQ64.Spec.KeyDomain
open FalconQ64.Spec.Storage (leValue leBytes)
open FalconQ64.Math.Storage (leBytes_succ leBytes_leValue leBytes_length pow256)

private abbrev St := List ℕ × ℕ × ℕ

private def bits (s : St) : ℕ := 8 * s.1.length + s.2.2

private def value (s : St) : ℕ := leValue s.1 + 256 ^ s.1.length * s.2.1

private structure Good (s : St) : Prop where
  bytes : ∀ b ∈ s.1, b < 256
  count : s.2.2 < 8
  residual : s.2.1 < 2 ^ s.2.2

private theorem value_append (l : List ℕ) (x : ℕ) :
    leValue (l ++ [x]) = leValue l + 256 ^ l.length * x := by
  induction l with
  | nil => simp [leValue]
  | cons b l ih =>
    simp only [List.cons_append, leValue, List.length_cons, pow_succ, ih]
    ring

private theorem flushed (l : List ℕ) (r c : ℕ) (hl : ∀ b ∈ l, b < 256)
    (hr : r < 2 ^ c) :
    Good (flushPublic l r c) ∧ bits (flushPublic l r c) = 8 * l.length + c ∧
      value (flushPublic l r c) = leValue l + 256 ^ l.length * r := by
  rw [flushPublic]
  split
  · rename_i hc
    have hrl : r / 256 < 2 ^ (c - 8) := by
      apply Nat.div_lt_of_lt_mul
      rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_add, show 8 + (c - 8) = c by omega]
      exact hr
    have hl' : ∀ b ∈ l ++ [r % 256], b < 256 := by
      intro b hb
      rcases List.mem_append.mp hb with h | h
      · exact hl b h
      · rw [List.mem_singleton.mp h]
        exact Nat.mod_lt _ (by decide)
    obtain ⟨hg, hb, hv⟩ := flushed _ _ _ hl' hrl
    refine ⟨hg, ?_, ?_⟩
    · simp only [hb, List.length_append, List.length_singleton]
      omega
    · rw [hv, value_append, List.length_append, List.length_singleton, pow_succ]
      calc
        _ = leValue l + 256 ^ l.length * (r % 256 + 256 * (r / 256)) := by ring
        _ = _ := by rw [Nat.mod_add_div]
  · rename_i hc
    exact ⟨⟨hl, Nat.lt_of_not_ge hc, hr⟩, rfl, rfl⟩
termination_by c
decreasing_by omega

private theorem step {s : St} (hs : Good s) {x : ℕ} (hx : x < 2 ^ 14) :
    Good (publicStep s x) ∧ bits (publicStep s x) = bits s + 14 ∧
      value (publicStep s x) = value s + 2 ^ bits s * x := by
  have hl : x * 2 ^ s.2.2 + s.2.1 < 2 ^ (s.2.2 + 14) := by
    rw [pow_add, Nat.mul_comm (2 ^ s.2.2)]
    exact lt_of_lt_of_le (Nat.add_lt_add_left hs.residual _)
      (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hx)
  have h32 : x * 2 ^ s.2.2 < 2 ^ 32 := by
    have hc := hs.count
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show s.2.2 + 14 ≤ 32 by omega)
    omega
  unfold publicStep
  rw [Nat.mod_eq_of_lt h32, Nat.or_comm, ← Nat.shiftLeft_eq,
    ← Nat.shiftLeft_add_eq_or_of_lt hs.residual, Nat.shiftLeft_eq]
  obtain ⟨hg, hb, hv⟩ := flushed _ _ _ hs.bytes hl
  refine ⟨hg, ?_, ?_⟩
  · rw [hb, bits, add_assoc]
  · rw [hv, value, bits, pow_add, ← pow256]
    ring

def pack : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + 2 ^ 14 * pack xs

private theorem fold (l : List ℕ) (hl : ∀ x ∈ l, x < 2 ^ 14) {s : St} (hs : Good s) :
    Good (l.foldl publicStep s) ∧ bits (l.foldl publicStep s) = bits s + 14 * l.length ∧
      value (l.foldl publicStep s) = value s + 2 ^ bits s * pack l := by
  induction l generalizing s with
  | nil => simp [hs, pack]
  | cons x l ih =>
    obtain ⟨hg, hb, hv⟩ := step hs (hl x List.mem_cons_self)
    obtain ⟨hg', hb', hv'⟩ := ih (fun y hy => hl y (List.mem_cons_of_mem x hy)) hg
    rw [List.foldl_cons]
    refine ⟨hg', ?_, ?_⟩
    · rw [hb', hb, List.length_cons]
      omega
    · rw [hv', hv, hb, pow_add, pack]
      ring

variable {n : ℕ} {f g : Poly n}

theorem residues (f g : Poly n) : ∀ x ∈ List.ofFn (publicKey n f g), x < 2 ^ 14 := by
  intro x hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  exact lt_trans (ZMod.val_lt _) (by decide : 12289 < 2 ^ 14)

/-- Both supported widths are byte aligned. The reservoir is empty. -/
theorem layout (hn : n = 512 ∨ n = 1024) (f g : Poly n) :
    encodePublic (logn n) (List.ofFn (publicKey n f g)) =
      logn n :: leBytes (14 * n / 8) (pack (List.ofFn (publicKey n f g))) := by
  have htag : logn n < 256 := by rcases hn with rfl | rfl <;> decide +kernel
  let s : St := ([logn n], 0, 0)
  have hs : Good s := ⟨by simpa [s] using htag, by simp [s], by simp [s]⟩
  obtain ⟨hg, hb, hv⟩ := fold _ (residues f g) hs
  let p := (List.ofFn (publicKey n f g)).foldl publicStep s
  have hp : 8 * p.1.length + p.2.2 = 8 + 14 * n := by
    simpa only [p, bits, s, List.length_singleton, List.length_ofFn, mul_one, add_zero] using hb
  have hc : p.2.2 < 8 := hg.count
  have hzero : p.2.2 = 0 := by omega
  have hn' : p.1.length = 14 * n / 8 + 1 := by omega
  have hr : p.2.1 < 2 ^ p.2.2 := hg.residual
  rw [hzero, pow_zero] at hr
  have hv' : leValue p.1 = logn n + 256 * pack (List.ofFn (publicKey n f g)) := by
    change value p = value s + 2 ^ bits s * pack _ at hv
    have hz : p.2.1 = 0 := by omega
    simp only [value, hz, mul_zero, add_zero] at hv
    simpa [s, bits, leValue] using hv
  unfold encodePublic
  rw [Nat.mod_eq_of_lt htag]
  change p.1 = _
  rw [← leBytes_leValue p.1 hg.bytes, hn', hv', leBytes_succ, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt htag, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt htag, zero_add]

theorem length (hn : n = 512 ∨ n = 1024) (f g : Poly n) :
    (encodePublic (logn n) (List.ofFn (publicKey n f g))).length = 1 + 14 * n / 8 := by
  rw [layout hn, List.length_cons, leBytes_length, add_comm]

theorem bytes (hn : n = 512 ∨ n = 1024) (f g : Poly n) :
    ∀ b ∈ encodePublic (logn n) (List.ofFn (publicKey n f g)), b < 256 := by
  rw [layout hn]
  intro b hb
  rcases List.mem_cons.mp hb with rfl | h
  · rcases hn with rfl | rfl <;> decide +kernel
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
    exact Nat.mod_lt _ (by decide)

private theorem digit (l : List ℕ) (hl : ∀ x ∈ l, x < 2 ^ 14) (i : ℕ) (hi : i < l.length) :
    pack l / 2 ^ (i * 14) % 2 ^ 14 = l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x l ih =>
    have hx := hl x List.mem_cons_self
    cases i with
    | zero =>
      rw [pack, Nat.zero_mul, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hx, List.getElem_cons_zero]
    | succ i =>
      have hh : (x + 2 ^ 14 * pack l) / 2 ^ 14 = pack l := by
        rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hx, zero_add]
      rw [pack, Nat.succ_mul, add_comm (i * 14), pow_add, ← Nat.div_div_eq_div_mul, hh,
        List.getElem_cons_succ, ih (fun y hy => hl y (List.mem_cons_of_mem x hy)) i (by simpa using hi)]

/-- Recover every NTT residue from the bytes hashed at registration. -/
theorem decode (hn : n = 512 ∨ n = 1024) (f g : Poly n) (i : Fin n) :
    field ((encodePublic (logn n) (List.ofFn (publicKey n f g))).drop 1) 14 i.val =
      publicKey n f g i := by
  rw [layout hn, List.drop_succ_cons, List.drop_zero, Secret.field_bytes _ _ _ _ (by omega),
    digit _ (residues f g) _ (by simp), List.getElem_ofFn]

end FalconQ64.Math.FullExpansion.Public
