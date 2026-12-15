-- A402918 R2. Exact signed intersections at the centre of cell (i,j).
import Std
namespace Spiral
set_option autoImplicit false
set_option maxHeartbeats 2000000
structure Cell where
  i : Int
  j : Int
def U (p : Cell) (x y : Int) : Int := if p.i < x ∧ p.j < y then 1 else 0
def box (p : Cell) (a b c d : Int) : Int :=
  U p b d - U p a d - U p b c + U p a c

theorem box_eq (p : Cell) (a b c d : Int) (ab : a ≤ b) (cd : c ≤ d) :
    box p a b c d = if a ≤ p.i ∧ p.i < b ∧ c ≤ p.j ∧ p.j < d then 1 else 0 := by
  unfold box U
  grind

inductive Dir | E | N | W | S
open Dir
structure Frame where
  dir : Dir
  u : Int
  v : Int

-- H y x X, V x y Y are the ray contributions of a directed segment
-- in local coordinates, translated by (u,v) after rotation.
def H (f : Frame) (p : Cell) (y x X : Int) : Int :=
  match f.dir with
  | E | W => 0
  | N => U p (f.u-y) (f.v+X) - U p (f.u-y) (f.v+x)
  | S => U p (f.u+y) (f.v-X) - U p (f.u+y) (f.v-x)
def V (f : Frame) (p : Cell) (x y Y : Int) : Int :=
  match f.dir with
  | E => U p (f.u+x) (f.v+Y) - U p (f.u+x) (f.v+y)
  | W => U p (f.u-x) (f.v-Y) - U p (f.u-x) (f.v-y)
  | N | S => 0
def localCell (f : Frame) (p : Cell) : Cell :=
  match f.dir with
  | E => ⟨p.i-f.u,p.j-f.v⟩
  | N => ⟨p.j-f.v,f.u-p.i-1⟩
  | W => ⟨f.u-p.i-1,f.v-p.j-1⟩
  | S => ⟨f.v-p.j-1,p.i-f.u⟩

def loop (f : Frame) (p : Cell) (a b c d : Int) : Int :=
  H f p c a b + V f p b c d + H f p d b a + V f p a d c
theorem loop_box (f : Frame) (p : Cell) (a b c d : Int) (ab : a ≤ b) (cd : c ≤ d) :
    loop f p a b c d = box (localCell f p) a b c d := by
  rw [box_eq _ _ _ _ _ ab cd]
  rcases f with ⟨dir,u,v⟩
  cases dir <;> simp only [loop,H,V,localCell,U] <;> grind

-- After 4j steps the endpoint is (-2j,-2j), facing east.
-- Each quartet has lengths 4j+1,4j+2,4j+3,4j+4 in that order.
def four (f : Frame) (p : Cell) : Nat → Int
  | 0 => 0
  | m+1 =>
    let t : Int := 2*(m:Int)
    four f p m + H f p (-t) (-t) (t+1) + V f p (t+1) (-t) (t+2)
    + H f p (t+2) (t+1) (-(t+2)) + V f p (-(t+2)) (t+2) (-(t+2))

def extra (f : Frame) (p : Cell) (m : Nat) : Int :=
  let t : Int := 2*(m:Int)
  four f p m - V f p 0 0 (-t) - H f p (-t) 0 (-t)
theorem extra_step (f : Frame) (p : Cell) (m : Nat) :
    let t := 2*(m:Int)
    extra f p (m+1) = extra f p m + box (localCell f p) 0 (t+1) (-t) (t+2)
                    + box (localCell f p) (-(t+2)) 0 (-(t+2)) (t+2) := by
  dsimp only
  rw [← loop_box f p _ _ _ _ (by omega) (by omega),
      ← loop_box f p _ _ _ _ (by omega) (by omega)]
  simp only [extra, four, Int.natCast_add, Int.natCast_one, Int.mul_add, Int.mul_one,loop]
  rcases f with ⟨dir,u,v⟩
  cases dir <;> simp only [V,H] <;> omega

def Bounds (p : Cell) (t w : Int) : Prop :=
  0 ≤ w ∧
  ((-t ≤ p.i ∧ p.i < 0 ∧ -t ≤ p.j ∧ p.j < t) → 0 < w) ∧
  (0 < w → (-t ≤ p.i ∧ p.i < t+1 ∧ -t ≤ p.j ∧ p.j < t))

theorem extra_bounds (f : Frame) (p : Cell) (m : Nat) :
    Bounds (localCell f p) (2*(m:Int)) (extra f p m) := by
  induction m with
  | zero =>
    rcases f with ⟨dir,u,v⟩
    cases dir <;> simp [extra,four,H,V,Bounds] <;> omega
  | succ m ih =>
    rw [extra_step, box_eq _ _ _ _ _ (by omega) (by omega),
        box_eq _ _ _ _ _ (by omega) (by omega)]
    unfold Bounds at *
    grind

inductive Tail | one | two | three
open Tail
def rest (r : Tail) (f : Frame) (p : Cell) (t : Int) : Int :=
  match r with
  | one => 0
  | two => V f p (t+1) (-t) (t+2)
  | three => V f p (t+1) (-t) (t+2) + H f p (t+2) (t+1) (-(t+2))

def period (r : Tail) (f : Frame) (p : Cell) (m : Nat) : Int :=
  let t := 2*(m:Int)
  four f p m + H f p (-t) (-t) (t+1) + rest r f p t

def reduced (r : Tail) (f : Frame) (p : Cell) (t : Int) : Int :=
  V f p 0 0 (-t) + H f p (-t) 0 (t+1) + rest r f p t

theorem reduce_period (r : Tail) (f : Frame) (p : Cell) (m : Nat) :
    period r f p m = reduced r f p (2*(m:Int)) + extra f p m := by
  rcases f with ⟨dir,u,v⟩
  cases dir <;> simp only [period,reduced,extra,H,V] <;> omega

-- Shift the origin to the rotation centre only for the third case.
def cycles (r : Tail) (t : Int) (g : Frame → Int) : Int :=
  match r with
  | one => g ⟨E,0,0⟩ + g ⟨N,t+1,-t⟩ + g ⟨W,2*t+1,1⟩ + g ⟨S,t,t+1⟩
  | two => g ⟨E,0,0⟩ + g ⟨W,t+1,t+2⟩
  | three => g ⟨E,0,-(t+2)⟩ + g ⟨S,-(t+2),0⟩ + g ⟨W,0,t+2⟩ + g ⟨N,t+2,0⟩
def wind (r : Tail) (m : Nat) (p : Cell) : Int :=
  cycles r (2*(m:Int)) (fun f => period r f p m)
def hit (w : Int) : Int := if w = 0 then 0 else 1

def core (r : Tail) (t : Int) (p : Cell) : Int :=
  let b := t+1
  match r with
  | one => box p 0 (2*t+1) (-t) (t+1)
  | two => box p 0 b (-t) (2*t+2)
  | three => box p 0 b (-(2*b)) 0 + box p (-(2*b)) 0 (-b) 0
           + box p (-b) 0 0 (2*b) + box p 0 (2*b) 0 b

theorem reduce_core (r : Tail) (t : Int) (p : Cell) :
    cycles r t (fun f => reduced r f p t) = core r t p := by
  cases r <;> simp only [cycles, reduced,rest,core,V,H,box] <;> grind

theorem wind_decomp (r : Tail) (m : Nat) (p : Cell) :
    wind r m p = core r (2*(m:Int)) p +
    cycles r (2*(m:Int)) (fun f => extra f p m) := by
  rw [← reduce_core]
  cases r <;> simp only [wind,cycles,reduce_period] <;> omega
end Spiral
