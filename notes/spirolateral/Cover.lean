-- A402918 R2. Pointwise, overlap counted once.
import Winding
namespace Spiral
open Dir Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000

def arms (r : Tail) (t : Int) (p : Cell) : Int :=
  let b := t+1
  match r with
  | one => box p (-t) 0 (-t) t + box p 1 (2*t+1) (-(2*t)) (-t)
     + box p (2*t+1) (3*t+1) (1-t) b + box p 0 (2*t) b (2*t+1)
  | two => box p (-t) 0 (-t) t + box p b (2*t+1) 2 (2*t+2)
  | three => box p (-t) 0 (-(2*b)) (-b) + box p (-(2*b)) (-b) 0 t
     + box p 0 t b (2*b) + box p b (2*b) (-t) 0

theorem cover (r : Tail) (m : Nat) (p : Cell) :
    hit (wind r m p) = core r (2*(m:Int)) p + arms r (2*(m:Int)) p := by
  rw [wind_decomp]
  let t := 2*(m:Int)
  have nonneg : 0 ≤ t := by omega
  change hit (core r t p + cycles r t (fun f => extra f p m)) = core r t p + arms r t p
  have B : ∀ f, Bounds (localCell f p) t (extra f p m) := fun f => extra_bounds f p m
  cases r with
  | one =>
    have a := B ⟨E,0,0⟩
    have b := B ⟨N,t+1,-t⟩
    have c := B ⟨W,2*t+1,1⟩
    have d := B ⟨S,t,t+1⟩
    simp only [Bounds, localCell] at a b c d
    simp only [hit,cycles,core,arms]
    simp (disch := omega) only [box_eq]
    grind (splits := 50)
  | two =>
    have a := B ⟨E,0,0⟩
    have b := B ⟨W,t+1,t+2⟩
    simp only [Bounds,localCell] at a b
    simp only [hit,cycles,core,arms]
    simp (disch := omega) only [box_eq]
    grind (splits := 50)
  | three =>
    have a := B ⟨E,0,-(t+2)⟩
    have b := B ⟨S,-(t+2),0⟩
    have c := B ⟨W,0,t+2⟩
    have d := B ⟨N,t+2,0⟩
    simp only [Bounds,localCell] at a b c d
    simp only [hit,cycles,core,arms]
    simp (disch := omega) only [box_eq]
    grind (splits := 50)
end Spiral
