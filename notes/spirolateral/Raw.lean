-- R3. A second specification, before opening the period decomposition.
import Target
namespace Spiral
open Dir
set_option autoImplicit false

-- k is positive on all indices used below. At time s the NEXT length is 1+s%k.
def advance (f : Frame) (d : Int) : Frame :=
  match f.dir with
  | E => ⟨N,f.u+d,f.v⟩
  | N => ⟨W,f.u,f.v+d⟩
  | W => ⟨S,f.u-d,f.v⟩
  | S => ⟨E,f.u,f.v-d⟩
def walk (k : Nat) : Nat → Frame
  | 0 => origin
  | s+1 => advance (walk k s) (((s%k : Nat):Int)+1)

-- Scale by two, so the cell centre and segment comparisons are integral.
def crossing (p : Cell) (a b : Frame) : Int :=
  if a.u = b.u ∧ 2*p.i+1 < 2*a.u ∧
       2*min a.v b.v < 2*p.j+1 ∧ 2*p.j+1 < 2*max a.v b.v then
    if b.v > a.v then 1 else -1
  else 0

def winding (p : Cell) (k : Nat) : Nat → Int
  | 0 => 0
  | s+1 => winding p k s + crossing p (walk k s) (walk k (s+1))

def back (k s : Nat) : Prop := walk k s = origin ∧ s%k = 0
def firstBack (k s : Nat) : Prop :=
  0 < s ∧ back k s ∧ ∀ i : Nat, 0 < i → i < s → ¬ back k i

-- t is a proposed duration. No rotation or closure assumption in rawCount.
def rawCount (k t N : Nat) (y : Int) : Int :=
  mass N (fun p => if winding ⟨p.i,p.j+y⟩ k t ≠ 0 then 1 else 0)
def duration (r : Tail) (m : Nat) : Nat := rounds r * order r m
def rawSeq (e : Nat) : Nat → Int
  | 0 => 0
  | j+1 =>
    let r := residue j
    let m := j/3
    rawCount (order r m) (duration r m) (6*m+3+e) (centerY r m)
def RawStatement : Prop :=
  (∀ j : Nat,
    let k := order (residue j) (j/3)
    0 < k ∧ k%4 ≠ 0 ∧ k - k/4 = j+1 ∧ firstBack k (duration (residue j) (j/3))) ∧
  (∀ (r : Tail) (m N : Nat) (p : Cell), 6*m+3 ≤ N →
    (p.i < -(N:Int) ∨ (N:Int) ≤ p.i ∨ p.j < -(N:Int) ∨ (N:Int) ≤ p.j) →
    winding ⟨p.i,p.j+centerY r m⟩ (order r m) (duration r m) = 0) ∧
  (∀ e n : Nat, rawSeq e n - 3*rawSeq e (n-3) + 3*rawSeq e (n-6)
    - rawSeq e (n-9) = numerator n)
end Spiral
