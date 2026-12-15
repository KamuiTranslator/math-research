-- A402918 R2. Operational specification. No reduced rectangles here.
import Winding
namespace Spiral
open Tail Dir
set_option autoImplicit false
set_option maxHeartbeats 3000000

def step (p : Cell) (d : Int) (s : Frame × Int) : Frame × Int :=
  let x := s.1.u
  let y := s.1.v
  let w := s.2
  match s.1.dir with
  | E => (⟨N,x+d,y⟩,w)
  | N => (⟨W,x,y+d⟩,w + (U p x (y+d) - U p x y))
  | W => (⟨S,x-d,y⟩,w)
  | S => (⟨E,x,y-d⟩,w + (U p x (y-d) - U p x y))
def run (p : Cell) (s : Frame × Int) : Nat → Frame × Int
  | 0 => s
  | j+1 => step p ((j:Int)+1) (run p s j)

def offset (r : Tail) : Nat := match r with | one => 1 | two => 2 | three => 3
def order (r : Tail) (m : Nat) : Nat := 4*m + offset r
def rounds (r : Tail) : Nat := match r with | one => 4 | two => 2 | three => 4

def repeated (p : Cell) (k : Nat) (s : Frame × Int) : Nat → Frame × Int
  | 0 => s
  | j+1 => run p (repeated p k s j) k

-- The first simultaneous return of both phases is lcm(4,k).
theorem phase (r : Tail) (m : Nat) :
    let k := order r m
    (rounds r * k) % 4 = 0 ∧
    ∀ j : Nat, 0 < j → j < rounds r → (j*k)%4 ≠ 0 := by
  cases r <;> simp only [order,offset,rounds]
  all_goals
    constructor
    · omega
    · intro j hj hj'
      have : j=1 ∨ j=2 ∨ j=3 := by omega
      rcases this with h|h|h <;> subst j <;> omega

def afterFour (f : Frame) (t : Int) : Frame :=
  match f.dir with
  | E => ⟨E,f.u-t,f.v-t⟩
  | N => ⟨N,f.u+t,f.v-t⟩
  | W => ⟨W,f.u+t,f.v+t⟩
  | S => ⟨S,f.u-t,f.v+t⟩
theorem quartets (p : Cell) (f : Frame) (w : Int) (m : Nat) :
    run p (f,w) (4*m) = (afterFour f (2*(m:Int)),w + four f p m) := by
  induction m with
  | zero =>
    rcases f with ⟨d,x,y⟩
    cases d <;> simp [run,afterFour,four]
  | succ m ih =>
    rw [show 4*(m+1)=4*m+1+1+1+1 by omega,run,run,run,run,ih]
    rcases f with ⟨d,x,y⟩
    cases d <;> simp only [step,afterFour,four,H,V,Prod.mk.injEq,Frame.mk.injEq] <;> grind

def finish (r : Tail) (f : Frame) (t : Int) : Frame :=
  let x := f.u
  let y := f.v
  let b := t+1
  let c := t+2
  match r,f.dir with
  | one,E => ⟨N,x+b,y-t⟩
  | one,N => ⟨W,x+t,y+b⟩
  | one,W => ⟨S,x-b,y+t⟩
  | one,S => ⟨E,x-t,y-b⟩
  | two,E => ⟨W,x+b,y+c⟩
  | two,N => ⟨S,x-c,y+b⟩
  | two,W => ⟨E,x-b,y-c⟩
  | two,S => ⟨N,x+c,y-b⟩
  | three,E => ⟨S,x-c,y+c⟩
  | three,N => ⟨E,x-c,y-c⟩
  | three,W => ⟨N,x+c,y-c⟩
  | three,S => ⟨W,x+c,y+c⟩

theorem one_round (p : Cell) (r : Tail) (f : Frame) (w : Int) (m : Nat) :
    run p (f,w) (order r m) = (finish r f (2*(m:Int)),w+period r f p m) := by
  rcases f with ⟨d,x,y⟩
  cases r <;> cases d <;>
    simp only [order,offset, Nat.add_succ,Nat.add_zero,run,quartets,step,afterFour,
               finish,period,rest,H,V,Prod.mk.injEq,Frame.mk.injEq] <;> grind

-- Translate the whole third walk vertically so its centre is the origin.
def start (r : Tail) (m : Nat) : Frame :=
  match r with
  | one | two => ⟨E,0,0⟩
  | three => ⟨E,0,-(2*(m:Int)+2)⟩
def actual (r : Tail) (m : Nat) (p : Cell) : Frame × Int :=
  repeated p (order r m) (start r m,0) (rounds r)
theorem actual_eq (r : Tail) (m : Nat) (p : Cell) :
    actual r m p = (start r m, wind r m p) := by
  cases r <;> simp only [actual,rounds,repeated,one_round,finish,start,wind,
                         cycles,Prod.mk.injEq,Frame.mk.injEq] <;> grind
end Spiral
