import CyHeight91Base

/-! KAMUI-MAHLER-FULL-20261215-S91-R1, paper R3, Lemma 5 and §5. -/
noncomputable section
namespace K91
open Cyclic88
set_option maxHeartbeats 2000000

private theorem htPair91 (A u : ℝ) :
    |u| ≤ 4 * (ht4 (A+u) * ht4 (A-u)) := by
  have l (x : ℝ) : 1 ≤ ht4 x := le_max_left _ _
  have a (x : ℝ) : |x|/4 ≤ ht4 x := le_max_right _ _
  have p (x : ℝ) : 0 ≤ ht4 x := le_trans zero_le_one (l x)
  have up := mul_le_mul_of_nonneg_left (l (A-u)) (p (A+u))
  have dn := mul_le_mul_of_nonneg_right (l (A+u)) (p (A-u))
  have e := abs_sub (A+u) (A-u)
  rw [show A+u-(A-u)=2*u by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at e
  linarith only [e,up,dn,a (A+u),a (A-u)]

private theorem realProduct91 (A C u v : ℝ) :
    |u*v|/16 ≤ ht4 (A+u)*ht4 (C+v)*ht4 (A-u)*ht4 (C-v) := by
  have h := mul_le_mul (htPair91 A u) (htPair91 C v) (abs_nonneg v)
    ((abs_nonneg u).trans (htPair91 A u))
  rw [abs_mul]
  linarith only [h]

private theorem negIm91 (A u : ℝ) : imHt4 A (-u) = imHt4 A u := by
  simp [imHt4,neg_div]

private theorem imagProduct91 (A C u v : ℝ) :
    |u*v|^2/256 ≤ imHt4 A u*imHt4 C v*imHt4 A (-u)*imHt4 C (-v) := by
  have l (x y : ℝ) : |y|/4 ≤ imHt4 x y := by
    refine le_trans (Real.le_sqrt_of_sq_le ?_) (le_max_right _ _)
    rw [div_pow, sq_abs, div_pow y]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have m := mul_le_mul (l A u) (l C v) (by positivity) ((by positivity : 0 ≤ |u|/4).trans (l A u))
  have z := mul_self_le_mul_self (by positivity) m
  rw [negIm91, negIm91, abs_mul]
  linarith only [z]

theorem realLower91 {B q : ℕ} {R x y : ℝ}
    (hB : 1 ≤ B) (hq : OKq B q)
    (hr : R = Real.sqrt ((B:ℝ)^2+1))
    (hx : x = Real.sqrt ((q:ℝ)*(R^2+B*R)))
    (hy : y = Real.sqrt ((q:ℝ)*(R^2-B*R)))
    (a b c d : ℤ) (hc : c≠0 ∨ d≠0) :
    (q:ℝ)*R/16 ≤ measure4 R x y a b c d := by
  have n := norm_lower91 hB hq hr hx hy c d hc
  exact (div_le_div_of_nonneg_right n (by norm_num : (0:ℝ)≤16)).trans
    (realProduct91 (a+b*R) (a-b*R) (c*x+d*y) (c*y-d*x))

theorem imagLower91 {B q : ℕ} {R x y : ℝ}
    (hB : 1 ≤ B) (hq : OKq B q)
    (hr : R = Real.sqrt ((B:ℝ)^2+1))
    (hx : x = Real.sqrt ((q:ℝ)*(R^2+B*R)))
    (hy : y = Real.sqrt ((q:ℝ)*(R^2-B*R)))
    (a b c d : ℤ) (hc : c≠0 ∨ d≠0) :
    (q:ℝ)^2*R^2/256 ≤ imMeasure4 R x y a b c d := by
  have n := norm_lower91 hB hq hr hx hy c d hc
  have qr : 0 ≤ (q:ℝ)*R := by rw [hr]; positivity
  rw [←mul_pow]
  exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ qr n 2) (by norm_num : (0:ℝ)≤256)).trans
    (imagProduct91 (a+b*R) (a-b*R) (c*x+d*y) (c*y-d*x))

/-- The numerator tuple for ix has c=4 and the other coordinates zero. -/
theorem imagEval91 (R x y : ℝ) (xp : 1 ≤ x) (yp : 0 ≤ y) :
    imMeasure4 R x y 0 0 4 0 = x^2*(max 1 y)^2 := by
  have pure (v : ℝ) : imHt4 0 (4*v) = max 1 |v| := by
    simp [imHt4,show 4*v/4=v by ring,Real.sqrt_sq_eq_abs]
  simp only [imMeasure4,negIm91,Int.cast_zero,Int.cast_ofNat,zero_mul,
    add_zero,sub_zero,pure,abs_of_nonneg yp,
    abs_of_nonneg (zero_le_one.trans xp),max_eq_right xp]
  ring

theorem imagUpper91 {B q : ℕ} {R x y : ℝ}
    (hB : 1 ≤ B) (hq : OKq B q)
    (hr : R = Real.sqrt ((B:ℝ)^2+1))
    (hx : x = Real.sqrt ((q:ℝ)*(R^2+B*R)))
    (hy : y = Real.sqrt ((q:ℝ)*(R^2-B*R))) :
    imMeasure4 R x y 0 0 4 0 ≤ 2*(q:ℝ)^2*R^2 := by
  obtain ⟨_,_,yp,xy,_,_,xp,yl,_⟩ := radical_data91 hB hq hr hx hy
  have yy : (max 1 y)^2 ≤ 2*y^2 := by
    rcases le_total 1 y with h|h
    · rw [max_eq_right h]; nlinarith only [sq_nonneg y]
    · rw [max_eq_left h]; linarith only [yl]
  rw [imagEval91 R x y xp yp]
  calc
    _ ≤ x^2*(2*y^2) := mul_le_mul_of_nonneg_left yy (sq_nonneg x)
    _ = 2*(x*y)^2 := by ring
    _ = 2*(q:ℝ)^2*R^2 := by rw [xy]; ring

#print axioms realLower91
#print axioms imagLower91
#print axioms imagEval91
#print axioms imagUpper91
end K91
