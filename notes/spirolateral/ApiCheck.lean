-- Area computations by rows and by rectangular regions.

import Complete
namespace Spiral
open Tail
set_option autoImplicit false

-- Sum of the row widths in each residue class.
def byRows (r : Tail) (m : Nat) : Int :=
  let u := (m:Int)
  let a := 2*u
  match r with
  | one => (2*a-1)*(4*a+1) + 2*(3*a+1) + 2*a*(2*a)
  | two => 2*((u-1)*(3*a+1) + (a+2)*(2*a+1))
  | three => 2*((a+1)*(2*a+1)+(3*a+3)+a*(4*a+4))

-- Area of the core and the exposed parts of the rectangles.
def byCoils (r : Tail) (m : Nat) : Int :=
  let a := 2*(m:Int)
  match r with
  | one => (2*a+1)*(2*a+1)+8*a*a
  | two => (a+1)*(3*a+2)+4*a*a
  | three => 4*((a+1)*(2*a+2) + a*(a+1))

theorem checked_predictions (r : Tail) (m N : Nat) (h : 6*m+3 ≤ N) :
    let k := order r m
    let t := duration r m
    firstBack k t ∧
    rawCount k t N (centerY r m) = byRows r m ∧
    rawCount k t N (centerY r m) = byCoils r m ∧
    rawCount k t N (centerY r m) = polynomial r m := by
  refine ⟨least_return _ _, ?_⟩
  rw [covered_count, counted_eq _ _ _ h]
  cases r <;> simp only [byRows, byCoils, polynomial] <;> grind

theorem decision_ai_001 :
    RawStatement ∧ ∀ (r : Tail) (m N : Nat), 6*m+3 ≤ N →
    let area := rawCount (order r m) (duration r m) N (centerY r m)
    area = byRows r m ∧ area = byCoils r m ∧ area = polynomial r m :=
  ⟨full_result, fun r m N h => (checked_predictions r m N h).2⟩

#print axioms Spiral.checked_predictions
#print axioms Spiral.decision_ai_001
end Spiral
