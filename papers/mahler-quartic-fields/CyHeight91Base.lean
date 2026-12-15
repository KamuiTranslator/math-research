import Common91
import Transfer88
import Unified90b

/-! KAMUI-MAHLER-FULL-20261215-S91-R1, paper R3 §§4 and 5.
The real and imaginary heights below use four times the coordinates.
The lower bound needs only B ≥ 1 and q ≥ 1. -/
noncomputable section
namespace K91
open Cyclic88
set_option maxHeartbeats 2000000

def imHt4 (u v : ℝ) := max 1 (Real.sqrt ((u/4)^2+(v/4)^2))

def imMeasure4 (R x y a : ℝ) (b c d : ℤ) : ℝ :=
  imHt4 (a+b*R) (c*x+d*y) * imHt4 (a-b*R) (c*y-d*x) *
  imHt4 (a+b*R) (-(c*x+d*y)) * imHt4 (a-b*R) (-(c*y-d*x))

/-- Descent on the denominator. A positive denominator d would yield
    the smaller positive denominator |z|−Bd for the same radical. -/
private theorem rad_descent (B : ℤ) (hB : 1 ≤ B) (z d : ℤ) (hd : 0 < d) :
    z^2 ≠ (B^2+1)*d^2 := by
  intro e
  have ez : |z|^2 = (B^2+1)*d^2 := by rw [sq_abs,e]
  have b : 0 < B := by omega
  have dd : 0 < d^2 := by positivity
  have pos : 0 < |z| - B*d := by
    nlinarith only [ez, dd, abs_nonneg z, mul_pos b hd]
  have lt : |z| - B*d < d := by
    have l : |z| < B*d+d := by
      nlinarith only [ez,abs_nonneg z,hd,mul_pos b hd, mul_pos b dd]
    linarith
  apply rad_descent B hB ((B^2+1)*d-B*|z|) (|z|-B*d) pos
  linear_combination -ez
termination_by d.natAbs
decreasing_by exact Int.natAbs_lt_natAbs_of_nonneg_of_lt pos.le lt

theorem norm_nonzero91 (B : ℤ) (hB : 1 ≤ B) (c d : ℤ) (hc : c≠0 ∨ d≠0) :
    c^2-d^2-2*B*c*d ≠ 0 := by
  intro e
  by_cases hd : d=0
  · subst d
    simp at e
    exact (hc.resolve_right (by simp)) e
  apply rad_descent B hB (c-B*d) |d| (abs_pos.mpr hd)
  rw [sq_abs]
  linear_combination e

/-- Positive roots, the two identities in the norm calculation, and
    the estimated square of the smaller root. -/
theorem radical_data91 {B q : ℕ} {R x y : ℝ}
    (hB : 1 ≤ B) (hq : OKq B q)
    (hr : R = Real.sqrt ((B:ℝ)^2+1))
    (hx : x = Real.sqrt ((q:ℝ)*(R^2+B*R)))
    (hy : y = Real.sqrt ((q:ℝ)*(R^2-B*R))) :
    1 ≤ R ∧ 0 ≤ x ∧ 0 ≤ y ∧ x*y = (q:ℝ)*R ∧ x^2-y^2 = 2*(q:ℝ)*B*R ∧
    (x+y)^2 = 2*(q:ℝ)*R*(R+1) ∧ 1 ≤ x ∧ 1/2 ≤ y^2 ∧ y^2 ≤ (q:ℝ) := by
  have r : 1 ≤ R := by rw [hr, Real.one_le_sqrt]; nlinarith [sq_nonneg (B:ℝ)]
  have rp : 0 < R := by linarith
  have Q : 1 ≤ (q:ℝ) := by exact_mod_cast (show 1 ≤ q from hq.1)
  have bp : 1 ≤ (B:ℝ) := by exact_mod_cast hB
  have rr : R^2=(B:ℝ)^2+1 := by rw [hr,Real.sq_sqrt (by positivity)]
  have br : (B:ℝ) < R := by nlinarith only [bp,r,rr]
  have m : 0 ≤ R^2-(B:ℝ)*R := by nlinarith only [mul_lt_mul_of_pos_right br rp]
  have xp : 0 ≤ x := by rw [hx]; positivity
  have yp : 0 ≤ y := by rw [hy]; positivity
  have X : x^2=(q:ℝ)*(R^2+B*R) := by rw [hx,Real.sq_sqrt (by positivity)]
  have Y : y^2=(q:ℝ)*(R^2-B*R) := by rw [hy,Real.sq_sqrt (by positivity)]
  have xy : x*y = (q:ℝ)*R := by
    have e : (x*y)^2=((q:ℝ)*R)^2 := by
      rw [mul_pow,X,Y]
      linear_combination (q:ℝ)^2*R^2*rr
    nlinarith only [e, mul_nonneg xp yp, show 0 ≤ (q:ℝ)*R by positivity]
  have yd : y^2*(R+B)=(q:ℝ)*R := by
    rw [Y]
    linear_combination (q:ℝ)*R*rr
  refine ⟨r,xp,yp,xy,?_,?_,?_,?_,?_⟩
  · linear_combination X-Y
  · linear_combination X+Y+2*xy
  · have xx : 1 ≤ R^2+(B:ℝ)*R := by nlinarith only [r, mul_nonneg (by positivity : 0 ≤ (B:ℝ)) rp.le]
    nlinarith only [xp,X, one_le_mul_of_one_le_of_one_le Q xx]
  · apply le_of_mul_le_mul_right _ (show 0 < R+B by positivity)
    linarith only [yd,br,mul_le_mul_of_nonneg_right Q rp.le]
  · apply le_of_mul_le_mul_right _ (show 0 < R+B by positivity)
    nlinarith only [yd,show 0 ≤ (q:ℝ)*B by positivity]

theorem norm_lower91 {B q : ℕ} {R x y : ℝ}
    (hB : 1 ≤ B) (hq : OKq B q)
    (hr : R = Real.sqrt ((B:ℝ)^2+1))
    (hx : x = Real.sqrt ((q:ℝ)*(R^2+B*R)))
    (hy : y = Real.sqrt ((q:ℝ)*(R^2-B*R)))
    (c d : ℤ) (hc : c≠0 ∨ d≠0) :
    (q:ℝ)*R ≤ |(c*x+d*y)*(c*y-d*x)| := by
  obtain ⟨r,_,_,xy,xx,_⟩ := radical_data91 hB hq hr hx hy
  have e := norm_nonzero91 B (by exact_mod_cast hB) c d hc
  have en : 1 ≤ |c^2-d^2-2*(B:ℤ)*c*d| := abs_pos.mpr e
  have er : (1:ℝ) ≤ |(c:ℝ)^2-d^2-2*(B:ℝ)*c*d| := by exact_mod_cast en
  have qp : 0 ≤ (q:ℝ)*R := mul_nonneg (by positivity) (by linarith)
  rw [Moving88.normProduct xy xx, abs_mul, abs_of_nonneg qp]
  simpa using mul_le_mul_of_nonneg_left er qp

#print axioms norm_nonzero91
#print axioms radical_data91
#print axioms norm_lower91
end K91
