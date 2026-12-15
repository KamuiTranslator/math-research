import Solution

namespace Spiral
open Tail Dir
set_option autoImplicit false

-- The actual state has not reset at any earlier positive block boundary.
theorem first_reset (r : Tail) (m : Nat) (p : Cell) :
    (atOrigin r m p).1 = origin ∧
    ∀ j : Nat, 0 < j → j < rounds r →
      (repeated p (order r m) (origin, 0) j).1.dir ≠ E := by
  constructor
  · let q : Cell := ⟨p.i,p.j - centerY r m⟩
    have hp : shift (centerY r m) q = p := by simp [q,shift]
    simpa only [hp] using congrArg Prod.fst (original r m q)
  · intro j hj h
    have hj' : j=1 ∨ j=2 ∨ j=3 := by
      cases r <;> simp [rounds] at h <;> omega
    rcases hj' with h' | h' | h' <;> subst j <;> cases r <;>
      simp [rounds,repeated,one_round,finish,origin] at *

-- Explicit all-n wording, directly as a radius-independent walk recurrence.
theorem result (e n : Nat) :
    seq e n - 3*seq e (n-3) + 3*seq e (n-6) - seq e (n-9)
      = numerator n := generating_function e n
#print axioms Spiral.first_reset
#print axioms Spiral.result
end Spiral
