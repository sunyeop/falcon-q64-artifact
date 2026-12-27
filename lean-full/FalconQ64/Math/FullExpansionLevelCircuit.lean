/-
Directed enclosures at every height, using the same index conventions
as the real expression. Separate evaluation of each homogeneous term
avoids interval subtraction at the last step.
-/
import FalconQ64.Math.FullExpansionLevelConstants

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Level.Bounds

open FalconQ64.Cert.Online
open FalconQ64.Cert.Online.Box (frac)
open FalconQ64.Cert.Online.BoxCircuit (u tau)

noncomputable section

local infixl:65 " +ᵇ " => Box.add
local infixl:65 " -ᵇ " => Box.sub
local infixl:70 " *ᵇ " => Box.mul
local infixl:70 " /ᵇ " => Box.div

def U (k : ℕ) (H E : Box) : ℕ → Box
  | 0 => frac 1821 1000 *ᵇ E
  | j+1 => (F j +ᵇ tau) *ᵇ U k H E j +ᵇ frac 4 1 *ᵇ tau *ᵇ (C k (j+1) *ᵇ H)

def split (h T : Box) := tau *ᵇ T +ᵇ Box.sqrt (frac 5 1) *ᵇ tau *ᵇ h

def down (k : ℕ) (H E T : Box) : ℕ → Box
  | 0 => T
  | d+1 =>
    let j := k-(d+1)
    let h := C k (j+1) *ᵇ H
    let t := down k H E T d
    t +ᵇ split h t +ᵇ D j *ᵇ U k H E j +ᵇ frac 2 1 *ᵇ tau *ᵇ h

def T (k : ℕ) (H E t : Box) (j : ℕ) := down k H E t (k-j)

def err (n k : ℕ) (H E t : Box) : ℕ → Box × Box
  | 0 =>
    let a := tau *ᵇ (C k 0 *ᵇ H)
    (a, G n 0 *ᵇ a)
  | j+1 =>
    let a := err n k H E t j
    let h := C k (j+1) *ᵇ H
    let s := split h (T k H E t (j+1))
    let noise := frac 2 1 *ᵇ tau *ᵇ h
    let gap := F j *ᵇ s +ᵇ D j *ᵇ a.1 +ᵇ noise
    (a.1 +ᵇ s +ᵇ tau *ᵇ U k H E j +ᵇ noise, a.2 +ᵇ G n j *ᵇ gap)

def eR (n k : ℕ) (H R : Box) := err n k H R Box.zero k

def input (n k : ℕ) (H R : Box) :=
  let a := eR n k H R
  A₁ n *ᵇ (R +ᵇ a.2) +ᵇ M n *ᵇ a.1 +ᵇ frac 2 1 *ᵇ BoxCircuit.u *ᵇ H

def phi (n k : ℕ) (H E : Box) : Box × Box :=
  let a := eR n k H E
  let b := err n k H E (input n k H E) k
  (a.2, b.2 +ᵇ A₂ n *ᵇ a.1 +ᵇ frac 2 1 *ᵇ BoxCircuit.u *ᵇ G n k *ᵇ H)

def weight (n : ℕ) := frac 5 4 *ᵇ ((Box.one +ᵇ Xi n) *ᵇ (Box.one +ᵇ Xi n))

def root (n : ℕ) := Box.sqrt (frac n 1)
def base (n k : ℕ) := phi n k Box.one Box.zero
def slope (n k : ℕ) := phi n k Box.zero (root n)

def dot (a b : Box × Box) := a.1 *ᵇ b.1 +ᵇ a.2 *ᵇ b.2

def bBox (n k : ℕ) :=
  let a := phi n k Box.one (root n)
  weight n *ᵇ dot a (base n k)

def aBox (n k : ℕ) :=
  let a := phi n k Box.one (root n)
  frac 10 1 *ᵇ frac n 1 *ᵇ (Xi n *ᵇ Xi n) +ᵇ weight n *ᵇ dot a (slope n k)

/-- Both bounds are positive and strictly below the comparison fraction. -/
def smaller (a : Box) (q : ℕ × ℕ) : Bool :=
  a.valid && decide (0 < q.2) && decide (0 < a.low) && decide (a.high * q.2 < q.1 * boxScale)

def table (n k : ℕ) : Bool :=
  smaller (bBox n k) (targets n).1 && smaller (aBox n k) (targets n).2.1

end

end FalconQ64.Math.FullExpansion.Level.Bounds
