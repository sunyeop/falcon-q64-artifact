/-
A uniform 640-byte block gives 64 fresh 80-bit inputs.
Both centers of a pair are computed from previously completed pairs.
-/
import FalconQ64.Spec.IndependentDist
import FalconQ64.Math.BlockUniform

set_option autoImplicit false

namespace FalconQ64.Math.IndependentBlockDist

open FalconQ64.Spec FalconQ64.Spec.IndependentGroup FalconQ64.Spec.PathDist
open FalconQ64.Spec.DirectGroup (Policy drawParams uniformPMF)
open FalconQ64.Math.DirectBlockDist (uniformPMF_apply uniformPMF_map_equiv uniformPMF_resample
  bind_map_comm leValue_inj drawParams_even drawParams_odd)
open scoped ENNReal

theorem le_inj (b b' : Block640) (s n : ℕ) (h : b.le s n = b'.le s n) :
    ∀ j < n, b.byte (s + j) = b'.byte (s + j) := by
  have hl := leValue_inj _ _ (by simp)
    (by intro x hx; obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx; exact byte_lt b _)
    (by intro x hx; obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx; exact byte_lt b' _) h
  intro j hj
  have := congrArg (fun l : List ℕ => l[j]?) hl
  simpa [hj] using this

/-- The two disjoint byte ranges are both recovered from the decoded inputs. -/
theorem decode_injective : Function.Injective decodeBlock := by
  intro b b' hd
  funext i
  apply Fin.ext
  have hb : ∀ c : Block640, (c i : ℕ) = c.byte i := fun c => by simp [Block640.byte, i.isLt]
  rw [hb b, hb b']
  by_cases hi : (i : ℕ) < 128
  · let j : Fin 64 := ⟨i.val / 2, by omega⟩
    have hpre := congrArg (fun d : Inputs64 => (d j).1.val) hd
    simp only [decodeBlock, prefixOf] at hpre
    have h := le_inj b b' (2 * j) 2 hpre (i.val % 2) (by omega)
    rwa [show 2 * j.val + i.val % 2 = i.val by dsimp [j]; omega] at h
  · let j : Fin 64 := ⟨(i.val - 128) / 8, by omega⟩
    have hlo := congrArg (fun d : Inputs64 => (d j).2.val) hd
    simp only [decodeBlock, lowWord] at hlo
    have h := le_inj b b' (prefixBytes + 8 * j) 8 hlo ((i.val - 128) % 8) (by omega)
    rwa [show prefixBytes + 8 * j.val + (i.val - 128) % 8 = i.val by dsimp [j, prefixBytes]; omega] at h

set_option exponentiation.threshold 8192 in
theorem card_block_eq : Fintype.card Block640 = Fintype.card Inputs64 := by
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
  norm_num

theorem decode_bijective : Function.Bijective decodeBlock :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨decode_injective, card_block_eq⟩

theorem decode_uniform : uniformBlock.map decodeBlock = uniformPMF Inputs64 := by
  have h : decodeBlock = Equiv.ofBijective _ decode_bijective := rfl
  rw [uniformBlock, h, uniformPMF_map_equiv]

/-- Every 64-tuple of 80-bit inputs is equally likely. -/
theorem decode80_uniform :
    uniformBlock.map (fun b i => pack80 (decodeBlock b i)) =
      uniformPMF (Fin 64 → Fin (2 ^ 80)) := by
  let e := Equiv.arrowCongr (Equiv.refl (Fin 64)) pack80
  change uniformBlock.map (e ∘ decodeBlock) = _
  rw [← PMF.map_comp, decode_uniform, uniformPMF_map_equiv]

/-- The joint probability of any assignment factors into 64 uniform masses. -/
theorem decode80_product (x : Fin 64 → Fin (2 ^ 80)) :
    uniformBlock.map (fun b i => pack80 (decodeBlock b i)) x =
      ∏ i : Fin 64, uniformPMF (Fin (2 ^ 80)) (x i) := by
  rw [decode80_uniform]
  simp only [uniformPMF_apply, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    Finset.prod_const, Finset.card_univ, ENNReal.inv_pow]

/-- The input used by draw j. No out-of-bounds value is used by a complete block. -/
def inputAt (d : Inputs64) (j : ℕ) : Input80 :=
  if h : j < 64 then d ⟨j, h⟩ else (0, 0)

/-- A sequential run on decoded randomness, from the next position j. -/
def run (deg : Degree) (π : Policy) : ℕ → List ℤ → ℕ → Inputs64 → List ℤ
  | 0, _, _, _ => []
  | m + 1, pre, j, d =>
    let z := drawInput deg (drawParams π pre) (inputAt d j)
    z :: run deg π m (pre ++ [z]) (j + 1) d

/-- Changing earlier inputs cannot affect this run once its prefix is fixed. -/
theorem run_congr (deg : Degree) (π : Policy) : ∀ (m : ℕ) (pre : List ℤ) (j : ℕ)
    (d d' : Inputs64), (∀ i : Fin 64, j ≤ i.val → d i = d' i) →
    run deg π m pre j d = run deg π m pre j d'
  | 0, _, _, _, _, _ => rfl
  | m + 1, pre, j, d, d', he => by
    have hj : inputAt d j = inputAt d' j := by
      unfold inputAt
      split
      · exact he _ le_rfl
      · rfl
    simp only [run, hj]
    rw [run_congr deg π m _ (j + 1) d d' (fun i hi => he i (by omega))]

/-- Integrate out exactly one fresh high/low pair and recurse on the rest. -/
theorem run_dist (deg : Degree) (π : Policy) : ∀ (m : ℕ) (pre : List ℤ) (j : ℕ),
    j + m ≤ 64 →
    (uniformPMF Inputs64).map (run deg π m pre j) = seqDist (blockKernel deg π) m pre
  | 0, pre, j, _ => by
    simp only [run, seqDist]
    exact PMF.map_const _ []
  | m + 1, pre, j, hj => by
    have hj' : j < 64 := by omega
    let i : Fin 64 := ⟨j, hj'⟩
    have hres := uniformPMF_resample (α := Inputs64) (γ := Input80)
      (fun d x => Function.update d i x) (fun d => d i)
      (by intro d x; simp) (by intro d x; simp)
    conv_lhs => rw [← hres]
    rw [PMF.map_bind]
    simp only [PMF.map_comp]
    rw [bind_map_comm, seqDist]
    change _ = ((uniformPMF Input80).map (drawInput deg (drawParams π pre))).bind _
    rw [PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun x => ?_)
    simp only [Function.comp_def]
    rw [← run_dist deg π m _ (j + 1) (by omega), PMF.map_comp]
    refine congrArg (fun f => (uniformPMF Inputs64).map f) (funext fun d => ?_)
    have hself : inputAt (Function.update d i x) j = x := by simp [inputAt, hj', i]
    simp only [Function.comp_def, run, hself]
    rw [run_congr deg π m _ (j + 1) (Function.update d i x) d (by
      intro k hk
      apply Function.update_of_ne
      intro h
      have he : k.val = j := congrArg Fin.val h
      omega)]

theorem run_add (deg : Degree) (π : Policy) : ∀ (a b : ℕ) (pre : List ℤ) (j : ℕ) (d : Inputs64),
    run deg π (a + b) pre j d = run deg π a pre j d ++
      run deg π b (pre ++ run deg π a pre j d) (j + a) d
  | 0, b, pre, j, d => by simp [run]
  | a + 1, b, pre, j, d => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [run]
    rw [run_add deg π a b]
    simp only [List.cons_append, List.append_assoc, List.nil_append,
      show j + 1 + a = j + (a + 1) by omega]

theorem draw_decode (deg : Degree) (w c : ℕ) (b : Block640) (j : ℕ) (hj : j < 64) :
    drawInput deg (w, c) (inputAt (decodeBlock b) j) =
      one deg c (prefixOf b j) (DirectGroup.scaledSquareOf w) (DirectGroup.scaleOf w) b j := by
  rw [inputAt, dite_eq_left hj]
  rfl

/-- The t-pair loop on actual bytes is the first 2t sequential draws. -/
theorem runSteps_eq (deg : Degree) (π : Policy) (b : Block640) : ∀ t, t ≤ 32 →
    runSteps deg π b t = run deg π (2 * t) [] 0 (decodeBlock b)
  | 0, _ => by simp [runSteps, run]
  | t + 1, ht => by
    have ih := runSteps_eq deg π b t (by omega)
    have hlen := runSteps_length deg π b t
    rw [show 2 * (t + 1) = 2 * t + 2 by ring, run_add, ← ih]
    simp only [runSteps, run, List.nil_append, zero_add]
    rw [drawParams_even π _ t hlen, draw_decode _ _ _ _ _ (by omega)]
    rw [drawParams_odd π _ _ t hlen, draw_decode _ _ _ _ _ (by omega)]
    simp only [pair, Nat.mod_eq_of_lt (show t < 32 by omega)]

theorem runBlock_eq (deg : Degree) (π : Policy) (b : Block640) :
    runBlock deg π b = run deg π 64 [] 0 (decodeBlock b) :=
  runSteps_eq deg π b 32 le_rfl

/-- A uniform 640-byte block gives the adaptive law of 64 fresh draws. -/
theorem uniform_block_dist_holds (deg : Degree) (π : Policy) :
    uniformBlock.map (runBlock deg π) = blockDist deg π := by
  have hf : runBlock deg π = run deg π 64 [] 0 ∘ decodeBlock :=
    funext fun b => runBlock_eq deg π b
  rw [hf, ← PMF.map_comp, decode_uniform, run_dist deg π 64 [] 0 (by norm_num)]
  rfl

/-- Any two distinct positions give a product of uniform 80-bit inputs. -/
theorem decode_two (i j : Fin 64) (hne : i ≠ j) :
    uniformBlock.map (fun b => (decodeBlock b i, decodeBlock b j)) =
      uniformPMF (Input80 × Input80) := by
  let observe (d : Inputs64) := (d i, d j)
  let replace (d : Inputs64) (x : Input80 × Input80) :=
    Function.update (Function.update d i x.1) j x.2
  have read : ∀ d x, observe (replace d x) = x := by
    intro d x
    simp [observe, replace, Function.update_of_ne hne]
  have restore : ∀ d x, replace (replace d x) (observe d) = d := by
    intro d x
    funext k
    by_cases h : k = j
    · subst k; simp [replace, observe]
    by_cases h' : k = i
    · subst k; simp [replace, observe, Function.update_of_ne hne]
    simp [replace, observe, Function.update_of_ne h, Function.update_of_ne h']
  have hres := uniformPMF_resample replace observe restore read
  change uniformBlock.map (observe ∘ decodeBlock) = _
  rw [← PMF.map_comp, decode_uniform, ← hres, PMF.map_bind]
  have he : ∀ d, observe ∘ replace d = id := fun d => funext (read d)
  simp only [PMF.map_comp, he, PMF.map_id, PMF.bind_const]

/-- Two outputs at a fixed slot, as used by the translated draw_pair function. -/
theorem uniform_pair_dist_holds (deg : Degree) (w c0 c1 slot : ℕ) (hs : slot < 32) :
    uniformBlock.map (pair deg w c0 c1 slot) =
      (K deg (w, c0)).bind fun z => (K deg (w, c1)).map (Prod.mk z) := by
  let i : Fin 64 := ⟨2 * slot, by omega⟩
  let j : Fin 64 := ⟨2 * slot + 1, by omega⟩
  have hne : i ≠ j := by
    intro h
    have e : 2 * slot = 2 * slot + 1 := congrArg Fin.val h
    omega
  let act (x : Input80 × Input80) := (drawInput deg (w, c0) x.1, drawInput deg (w, c1) x.2)
  have he : pair deg w c0 c1 slot = act ∘ (fun b => (decodeBlock b i, decodeBlock b j)) := by
    funext b
    simp only [pair, Nat.mod_eq_of_lt hs]
    rfl
  rw [he, ← PMF.map_comp, decode_two i j hne, DirectBlockDist.uniformPMF_prod,
    PMF.map_bind, K, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun x => ?_)
  rw [PMF.map_comp]
  change _ = (K deg (w, c1)).map _
  rw [K, PMF.map_comp]
  rfl

end FalconQ64.Math.IndependentBlockDist
