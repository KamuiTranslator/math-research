import Bad17
import SharedRotation
/- KT84-FULL 01-19
   Crossings x,y occur at 0,1 and again at 2,3 (swapped if r).
   External inputs L_i,R_i,L_j,R_j are 0..3. Internal darts 4..11.
   Output below 4 means "continue with the OLD successor of this port".
   The old exterior is arbitrary. Use exactly Segment's vertex rotation
   through I14b LabelRotation.slot, not a second rotation table. -/
namespace KT84.Ports19
open KamuiKnot.Sphere.LabelRotation
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

def spin (p h r : Bool) (j : Nat) : Nat :=
  let b := if r then 3 else 2
  let c := if r then 2 else 3
  let x := slot (if p then 0 else b) (if p then b else 0) (!h) j
  let y := slot (if p then 1 else c) (if p then c else 1) h j
  4 + (x.getD (y.getD 100))

def next (p h r same : Bool) (k : Nat) : Nat :=
  let f := spin p h r
  match k with
  | 0 => f 0
  | 1 => f (if same then 7 else 3)
  | 2 => f 4
  | 3 => f 7
  | 4 => 1
  | 5 => f 2
  | 6 => f 1
  | 7 => if same then f 4 else 0
  | 8 => if same then f 3 else 3
  | 9 => f 6
  | 10 => f 5
  | 11 => if same then 0 else 2
  | _ => 104

def u (p h r same : Bool) := if same then 0 else if ((p==h) != r) then 1 else 0
def v (p h r same : Bool) := if same then (if r then 0 else 1) else if p==h then 2 else 3
def exch (a b i : Nat) := if i=a then b else if i=b then a else i

def lensA (p h r : Bool) := if ((p==h) != r) then 5 else 6
def lensB (p h : Bool) := if p==h then 10 else 9
def stops (p h r same : Bool) : List Nat :=
  [lensA p h r] ++ if same && r then [if p==h then 7 else 8] else []

def follow (f : Nat → Nat) (s : List Nat) : Nat → Nat → Nat
  | 0, _ => 100
  | n+1, i =>
    let j := f i
    if j < 4 ∨ j ∈ s then j else follow f s n j

def ports (same : Bool) := if same then 2 else 4
def contract (p h r same : Bool) : Bool :=
  let f := next p h r same
  let a := lensA p h r
  let b := lensB p h
  (f a == b && f b == a) &&
  (!(same && r) || f (if p==h then 7 else 8) == (if p==h then 7 else 8)) &&
  (List.range (ports same)).all (fun i =>
    follow f [] 10 i == exch (u p h r same) (v p h r same) i) &&
  (List.range 8).all (fun i =>
    let j := follow f (stops p h r same) 10 (4+i)
    decide (j < ports same ∨ j ∈ stops p h r same)) &&
  (List.range 12).all (fun i => decide (f i < 12))

theorem boundary : ∀ p h r same : Bool, contract p h r same = true := by decide +kernel

theorem dir (p h r : Bool) :
    let s := if p==h then r else !r
    u p h r false = (if !s then 1 else 0) ∧
    v p h r false = (if (s != r) then 3 else 2) := by
  cases p <;> cases h <;> cases r <;> decide +kernel

theorem trace {C D : Nat → Nat} {f : Nat → Nat} {s : List Nat}
    (inv : ∀ i < 12, C i = if f i < 4 then D (f i) else C (f i))
    (bounded : ∀ i < 12, f i < 12)
    (n i : Nat) (hi : i < 12) (hf : follow f s n i < 12) :
    C i = if follow f s n i < 4 then D (follow f s n i) else C (follow f s n i) := by
  induction n generalizing i with
  | zero => simp [follow] at hf
  | succ n ih =>
    rw [inv i hi]
    by_cases z : f i < 4 ∨ f i ∈ s
    · simp only [follow,if_pos z]
    · have h : ¬ f i < 4 := fun e => z (.inl e)
      simp only [follow,if_neg z] at hf ⊢
      rw [if_neg h]
      exact ih _ (bounded i hi) hf

#print axioms boundary
#print axioms dir
#print axioms trace
end KT84.Ports19
