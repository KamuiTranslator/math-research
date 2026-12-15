import CyHeight91Lower
import CyHeight91Window

/-! KAMUI-MAHLER-FULL-20261215-S91-R1. Paper R3 §§4 and 5.
The input to the lower bounds is any numerator tuple with c or d nonzero.
The input to the real construction is the moving interval from §4. -/
noncomputable section
namespace K91
open Cyclic88
set_option maxHeartbeats 2000000

/-- The numerator tuple (4a,4b,4,0) represents a+bR+x. -/
theorem realEval91 (R x y : ℝ) (a b : ℤ) :
    measure4 R x y ((4*a:ℤ):ℝ) (4*b) 4 0 =
    max 1 |a+b*R+x| * max 1 |a-b*R+y| * max 1 |a+b*R-x| * max 1 |a-b*R-y| := by
  have e (z : ℝ) : ht4 (4*z) = max 1 |z| := by
    unfold ht4
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4),show 4*|z|/4=|z| by ring]
  simp only [← e]
  unfold measure4
  push_cast
  ring_nf

/-- Two small conjugates have modulus at most 1/2 and 3/2.
    Their two partners have modulus at most 6bR and 5b respectively. -/
theorem realPartners91 {a b R x y : ℝ}
    (hr : 1 ≤ R) (hb : 1 ≤ b) (xp : 0 ≤ x) (yp : 0 ≤ y)
    (ys : y^2 ≤ 3*b^2) (dl : 0 ≤ x+y-2*b*R) (du : x+y-2*b*R < 1)
    (ha : |a-(b*R-y)| ≤ 1/2) :
    |a+b*R+x| ≤ 6*b*R ∧ |a-b*R+y| ≤ 1/2 ∧
    |a+b*R-x| ≤ 3/2 ∧ |a-b*R-y| ≤ 5*b := by
  have br : b ≤ b*R := by simpa using mul_le_mul_of_nonneg_left hr (zero_le_one.trans hb)
  have yu : y ≤ 2*b := by
    by_contra! h
    have m := pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 2*b) h.le 2
    nlinarith only [m,ys,hb]
  obtain ⟨al,au⟩ := abs_le.mp ha
  refine ⟨abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩
  all_goals linarith only [br,hb,xp,yp,yu,dl,du,al,au]

/-- A quantitative version of the upper bound, before relaxing its constant. -/
theorem realConstruct91 {B q : ℕ} {R x y : ℝ}
    (hB : 1 ≤ B) (hq : OKq B q)
    (hr : R = Real.sqrt ((B:ℝ)^2+1))
    (hx : x = Real.sqrt ((q:ℝ)*(R^2+B*R)))
    (hy : y = Real.sqrt ((q:ℝ)*(R^2-B*R)))
    {T : ℕ} (ht : 1 ≤ T) (hw : InWindow R T q) :
    ∃ a b : ℤ, measure4 R x y ((4*a:ℤ):ℝ) (4*b) 4 0 ≤ 45*(q:ℝ)*R := by
  obtain ⟨r,xp,yp,_,_,sum,_,_,ys⟩ := radical_data91 hB hq hr hx hy
  obtain ⟨b,hb,bl,bu,dl,du⟩ := realWindow91 r (add_nonneg xp yp) sum ht hw
  obtain ⟨a,ha⟩ := nearest91 ((b:ℝ)*R-y)
  obtain ⟨e,f,g,h⟩ := realPartners91 r hb xp yp (ys.trans bu) dl du ha
  have rp := zero_le_one.trans r
  have br : 1 ≤ (b:ℝ)*R := one_le_mul_of_one_le_of_one_le hb r
  refine ⟨a,b,?_⟩
  rw [realEval91]
  push_cast
  calc
    _ ≤ (6*(b:ℝ)*R) * 1 * (3/2) * (5*b) := by
      gcongr
      · exact max_le (by linarith only [br]) e
      · exact max_le le_rfl (f.trans (by norm_num))
      · exact max_le (by norm_num) g
      · exact max_le (by linarith only [hb]) h
    _ = 45*(b:ℝ)^2*R := by ring
    _ ≤ 45*(q:ℝ)*R := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bl (by norm_num)) rp

theorem realUpper91 {B q : ℕ} {R x y : ℝ}
    (hB : 1 ≤ B) (hq : OKq B q)
    (hr : R = Real.sqrt ((B:ℝ)^2+1))
    (hx : x = Real.sqrt ((q:ℝ)*(R^2+B*R)))
    (hy : y = Real.sqrt ((q:ℝ)*(R^2-B*R)))
    {T : ℕ} (ht : 1 ≤ T) (hw : InWindow R T q) :
    ∃ a b : ℤ, measure4 R x y ((4*a:ℤ):ℝ) (4*b) 4 0 ≤ 10^6*(q:ℝ)*R := by
  obtain ⟨a,b,h⟩ := realConstruct91 hB hq hr hx hy ht hw
  refine ⟨a,b,h.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
    (Nat.cast_nonneg _)) (by rw [hr];positivity)

#print axioms realEval91
#print axioms realPartners91
#print axioms realConstruct91
#print axioms realUpper91
#print axioms realLower91
#print axioms imagUpper91
#print axioms imagLower91
end K91
