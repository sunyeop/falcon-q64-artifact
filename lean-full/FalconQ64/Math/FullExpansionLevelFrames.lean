/-
A full traversal trace records the input and return at each node.
Out-of-range array coordinates are deliberately excluded. The same
indices and the same history are used with both arithmetic records.
-/
import FalconQ64.Math.FullExpansionLevelDrive

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Level

open FalconQ64.Spec.Walk
open FalconQ64.Spec.Storage (ExpandedKey)
open FalconQ64.Spec.KeyDomain (Poly KeyCond)
open FalconQ64.Math.WalkError
open FalconQ64.Cert.Online (tauR RotationClose uR)
open FalconQ64.Spec.Fixed (InWord fixedArith)

noncomputable section

variable {S : Tables} {t : ExpandedKey} {n k d p : ℕ} {f g F G : Poly n}
  {b : Bool} {res : ℕ → ℤ} {z : History} {x : WalkPoly ℤ}

structure Frame where
  tree : Bool
  depth : ℕ
  index : ℕ
  input : List ℤ
  output : List ℤ

def frame (A : Arith ℤ) (n : ℕ) (b : Bool) (res : ℕ → ℤ) (z : History)
    (k d p : ℕ) (x : WalkPoly ℤ) : Frame :=
  let indices := List.range (width k)
  ⟨b,d,p,indices.map x,(indices.map (walkTree A n b res z k d p x).ret)⟩

def secondHalf (A : Arith ℤ) (k : ℕ) (x : WalkPoly ℤ) : WalkPoly ℤ :=
  (A.split (width (k+1)) x).2

def changeAt (A : Arith ℤ) (n : ℕ) (b : Bool) (res : ℕ → ℤ) (z : History)
    (k d p : ℕ) (x : WalkPoly ℤ) : WalkPoly ℤ :=
  A.correct (width (k+1)) d (pos b d p)
    (walkTree A n b res z k (d+1) (2*p+1) (secondHalf A k x)).ret

def firstHalf (A : Arith ℤ) (n : ℕ) (b : Bool) (res : ℕ → ℤ) (z : History)
    (k d p : ℕ) (x : WalkPoly ℤ) : WalkPoly ℤ :=
  let y := (A.split (width (k+1)) x).1
  let c := changeAt A n b res z k d p x
  fun i => if b then A.sub (y i) (c i) else A.add (y i) (c i)

def restored (A : Arith ℤ) (n : ℕ) (b : Bool) (res : ℕ → ℤ) (z : History)
    (k d p : ℕ) (x : WalkPoly ℤ) : WalkPoly ℤ :=
  let y := (walkTree A n b res z k (d+1) (2*p) (firstHalf A n b res z k d p x)).ret
  let c := changeAt A n b res z k d p x
  fun i => if b then A.add (y i) (c i) else A.sub (y i) (c i)

def frames (A : Arith ℤ) (n : ℕ) (b : Bool) (res : ℕ → ℤ) (z : History) :
    ℕ → ℕ → ℕ → WalkPoly ℤ → List Frame
  | 0,d,p,x => [frame A n b res z 0 d p x]
  | k+1,d,p,x =>
    frame A n b res z (k+1) d p x ::
      (frames A n b res z k (d+1) (2*p+1) (secondHalf A k x) ++
       frames A n b res z k (d+1) (2*p) (firstHalf A n b res z k d p x))

theorem frames_length (A : Arith ℤ) (n : ℕ) (b : Bool) (res : ℕ → ℤ) (z : History)
    (k d p : ℕ) (x : WalkPoly ℤ) :
    (frames A n b res z k d p x).length + 1 = width k := by
  induction k generalizing d p x with
  | zero => simp [frames,width]
  | succ k ih =>
    rw [frames,List.length_cons,List.length_append,show width (k+1) = width k * 2 from pow_succ ..]
    have hr := ih (d+1) (2*p+1) (secondHalf A k x)
    have hl := ih (d+1) (2*p) (firstHalf A n b res z k d p x)
    omega

def OutputEq (A B : Arith ℤ) (n : ℕ) (b : Bool) (res : ℕ → ℤ) (z : History)
    (k d p : ℕ) (y x : WalkPoly ℤ) :=
  ∀ i < width k, (walkTree A n b res z k d p y).ret i = (walkTree B n b res z k d p x).ret i ∧
    InWord ((walkTree B n b res z k d p x).ret i)

structure Replay (A B : Arith ℤ) (n : ℕ) (b : Bool) (res : ℕ → ℤ) (z : History)
    (k d p : ℕ) (y x : WalkPoly ℤ) : Prop where
  ret : OutputEq A B n b res z k d p y x
  visits : (walkTree A n b res z k d p y).visits = (walkTree B n b res z k d p x).visits
  nodes : frames A n b res z k d p y = frames B n b res z k d p x

variable {A B : Arith ℤ} {y : WalkPoly ℤ}

theorem frame_eq (hy : ∀ i < width k, y i = x i)
    (ho : OutputEq A B n b res z k d p y x) :
    frame A n b res z k d p y = frame B n b res z k d p x := by
  have hi : (List.range (width k)).map y = (List.range (width k)).map x :=
    List.map_congr_left fun _ hm => hy _ (List.mem_range.mp hm)
  have hr : (List.range (width k)).map (walkTree A n b res z k d p y).ret =
      (List.range (width k)).map (walkTree B n b res z k d p x).ret :=
    List.map_congr_left fun _ hm => (ho _ (List.mem_range.mp hm)).1
  simp only [frame,hi,hr]

theorem replay_zero (hy : ∀ i < width 0, y i = x i)
    (ho : OutputEq A B n b res z 0 d p y x)
    (hv : (walkTree A n b res z 0 d p y).visits = (walkTree B n b res z 0 d p x).visits) :
    Replay A B n b res z 0 d p y x :=
  ⟨ho,hv,by rw [frames,frames,frame_eq hy ho]⟩

theorem replay_step (hy : ∀ i < width (k+1), y i = x i)
    (ho : OutputEq A B n b res z (k+1) d p y x)
    (hr : Replay A B n b res z k (d+1) (2*p+1) (secondHalf A k y) (secondHalf B k x))
    (hl : Replay A B n b res z k (d+1) (2*p)
      (firstHalf A n b res z k d p y) (firstHalf B n b res z k d p x)) :
    Replay A B n b res z (k+1) d p y x :=
  ⟨ho,congrArg₂ List.append hr.visits hl.visits,
    by rw [frames,frames,frame_eq hy ho,hr.nodes,hl.nodes]⟩


end

end FalconQ64.Math.FullExpansion.Level
