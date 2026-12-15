import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.Ring.Abs

namespace Cyclic88
set_option maxHeartbeats 2400000
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
theorem circle {c d p s R : F} (sum : p^2+s^2=2*R^2) :
    (c*p+d*s)^2+(c*s-d*p)^2=2*R^2*(c^2+d^2) ∧
    (p+s)*(c*p+d*s)-(p-s)*(c*s-d*p)=2*R^2*(c+d) := by
  constructor
  · linear_combination (c^2+d^2)*sum
  · linear_combination (c+d)*sum

theorem forceGap {R N B E U V b S T z l : F}
    (r : 0<R) (n : 1≤N) (p : 1≤B) (range : 64*B^2≤R)
    (cap : N ≤ B^2) (e : 0≤E) (budget : N*E ≤ B^2)
    (f : |U-2*b*R| ≤ 2*E) (g : |V| ≤ E)
    (large : |U+2*b*R| ≤ 8*N*R)
    (s : |S| ≤ 2*R) (t : |T| ≤ 2*R) (q : |b| ≤ 2*N)
    (corr : R*|S-2*R| ≤ B^2)
    (id : 2*R^2*z=(U-2*b*R)*(U+2*b*R)+V^2)
    (lin : 2*R^2*l=S*(U-2*b*R)-T*V+2*R*b*(S-2*R)) :
    |z|<1 ∧ |l|<1 := by
  have er : E ≤ B^2 := le_trans (by nlinarith : E ≤ N*E) budget
  have bp : 0 ≤ B^2 := sq_nonneg B
  have np : 0 ≤ N := by linarith
  have rr : 0 < 2*R^2 := by positivity
  have e2 : E^2 ≤ R*B^2 := by
    rw [sq];exact mul_le_mul (by linarith) er e r.le
  have bw : B^2 * R ≤ R^2 / 64 := by
    nlinarith only [mul_le_mul_of_nonneg_right range r.le]
  constructor
  · apply lt_of_mul_lt_mul_left _ rr.le
    rw [←abs_of_pos rr,←abs_mul,id,mul_one,abs_of_pos rr]
    apply lt_of_le_of_lt (abs_add_le _ _)
    rw [abs_mul,abs_of_nonneg (sq_nonneg V)]
    have x := mul_le_mul f large (abs_nonneg _) (by positivity)
    have y : V^2 ≤ E^2 := by nlinarith [sq_abs V, mul_self_le_mul_self (abs_nonneg _) g]
    nlinarith only [x,y,e2,mul_le_mul_of_nonneg_right budget r.le,bw,sq_pos_of_pos r]
  · apply lt_of_mul_lt_mul_left _ rr.le
    rw [←abs_of_pos rr,←abs_mul,lin,mul_one,abs_of_pos rr]
    refine lt_of_le_of_lt (abs_add_le _ _) ?_
    have a : |S*(U-2*b*R)-T*V| ≤ 2*R*(2*E)+2*R*E := by
      apply le_trans (abs_sub _ _)
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul s f (abs_nonneg _) (by positivity)) (mul_le_mul t g (abs_nonneg _) (by positivity))
    have d : |2*R*b*(S-2*R)| ≤ 4*B^2*B^2 := by
      rw [abs_mul,abs_mul,abs_of_pos (show 0<2*R by positivity)]
      have y := mul_le_mul (show |b| ≤ 2*B^2 by linarith) corr
          (mul_nonneg r.le (abs_nonneg _)) (by positivity)
      nlinarith only [y]
    nlinarith only [a,d,mul_le_mul_of_nonneg_right er r.le,bw,mul_le_mul_of_nonneg_right range bp,sq_pos_of_pos r]

theorem lock {c d b : ℤ} (u : c^2+d^2=2*b^2) (v : c+d=2*b) :
    c=b ∧ d=b := by
  have : (c-d)^2=0 := by linear_combination 2*u-(c+d+2*b)*v
  have e := sq_eq_zero_iff.mp this
  omega
#print axioms circle
#print axioms forceGap
#print axioms lock
end Cyclic88
