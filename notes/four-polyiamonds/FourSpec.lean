-- Integers, unit triangle area.
import Std
namespace Four
set_option autoImplicit false

-- a,b,c,d are any ordering of the four areas.
def DefectOne (n a b c d : Int) : Prop :=
  a+b+c+d = 6*(n*n) ∧
  max (max a b) (max c d) - min (min a b) (min c d) = 1

def Near (n a : Int) : Prop := 2*a=3*(n*n)-1 ∨ 2*a=3*(n*n)+1
def Close (a b : Int) : Prop := a ≤ b+1 ∧ b ≤ a+1

-- In form (i), order the areas with a singleton first, or with the
-- smaller cap containing a,b. In a central split, a is the selected
-- piece in that half from the three alternatives of Lemma 7.3's proof.
def HalfCut (n a : Int) : Prop :=
  (∃ c : Int, 0 < c ∧ c < n ∧ a = (2*n-c)*(2*n-c)-n*n) ∨
  (∃ c : Int, -n < c ∧ c ≤ 0 ∧ a = 2*n*(n+c)) ∨
  (∃ c : Int, 0 < c ∧ c < n ∧ a = (n-c)*(n-c))

def Chord (n a b : Int) : Prop :=
  (∃ m : Int, 1 ≤ m ∧ m ≤ n ∧
    (a=(n+m)*(n+m)-n*n ∨ a=6*(n*n)-((n+m)*(n+m)-n*n))) ∨
  (∃ h : Int, 0 ≤ h ∧ h < n ∧ a+b=(2*n-h)*(2*n-h)-n*n ∧ (h=0 → HalfCut n a))

def phi (n x y : Int) := 2*x*y - (max (x-n) 0)*(max (x-n) 0)
                               - (max (y-n) 0)*(max (y-n) 0)
-- The excluded equation is precisely the reflecting pair of Lemma 7.2.
def TwoY (n a b : Int) : Prop :=
  ∃ p q k : Int, 1 ≤ k ∧
    1 ≤ n+p ∧ 1 ≤ n+p+q ∧ 1 ≤ n-p-k ∧ 1 ≤ n-p-q-k ∧
    k ≠ -(2*p+q) ∧ a = phi n (n+p) (n+p+q) ∧ b = phi n (n-p-k) (n-p-q-k)

def F (n x z : Int) := 2*(n-x)*(n+z) - (if x<0 then x*x else 0)
                                     - (if z>0 then z*z else 0)
-- The two unsplit sectors, in increasing order after normalization.
-- Equal sectors in area would be congruent by Lemmas 4.5 and 4.7.
def YT (n a b : Int) : Prop :=
  ∃ p q : Int, 0 ≤ p ∧ 0 ≤ q ∧ p+q < n ∧ a ≠ b ∧
    ((a=F n q (-(p+q)) ∧ b=F n p q) ∨
     (a=F n p q ∧ b=F n (-(p+q)) p) ∨
     (a=F n q (-(p+q)) ∧ b=F n (-(p+q)) p))

def ThreeCases : Prop :=
  ∀ n a b c d : Int, 2 ≤ n → DefectOne n a b c d →
  ¬ (Chord n a b ∨ TwoY n a b ∨ YT n a b)
end Four
