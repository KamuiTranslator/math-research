-- Independent restatement of the two conjectured formulas of OEIS A402918 #11.
-- No imports of the solver or of its statement.
import Std
namespace PublicClaim
set_option autoImplicit false
def top (n : Nat) : Int :=
  [0,1,2,8,54,34,72,41,20,16].getD n 0

def Explicit (a : Nat → Int) : Prop :=
  ∀ m : Nat,
    let n := 3*(m:Int)
    3*a (3*m+1) = 16*(n+1)^2 - 24*(n+1) + 11 ∧
    9*a (3*m+2) = 28*(n+2)^2 - 82*(n+2) + 70 ∧
    3*a (3*m+3) = 16*(n+3)^2 - 56*(n+3) + 48

def Series (a : Nat → Int) : Prop :=
  a 0 = 0 ∧ ∀ n : Nat, a n - 3*a (n-3) + 3*a (n-6) - a (n-9) = top n
end PublicClaim
