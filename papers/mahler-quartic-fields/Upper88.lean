import Raw88

namespace Cyclic88
set_option maxHeartbeats 2500000
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
def unitH (z : F) := max 1 |z|

theorem upperRadical {R B p s a : F}
    (bp : 1≤B) (range : 64*B^2≤R)
    (p0 : 0≤p) (s0 : 0≤s)
    (pp : p^2=R^2+B*R) (sp : s^2=R^2-B*R)
    (a0 : R-1≤a) (a1 : a≤R) :
    unitH (a+R+(p+s))*unitH (a-R+(s-p))*
      unitH (a+R-(p+s))*unitH (a-R-(s-p)) ≤ 36*(R*B^2) := by
  have r : 1≤R := by nlinarith
  have rp : 0<R := by linarith
  have pr : (p+s)*(p-s)=2*B*R := by nlinarith
  have a2 : (p+s)^2+(p-s)^2=4*R^2 := by nlinarith
  have ss : p+s≤2*R := by nlinarith [sq_nonneg (p-s)]
  have t : (p-s)^2≤2*B^2 := by
    apply le_of_mul_le_mul_left _ (show 0<2*R^2 by positivity)
    have h := mul_le_mul_of_nonneg_right (show 2*R^2≤(p+s)^2 by nlinarith [mul_nonneg p0 s0]) (sq_nonneg (p-s))
    rw [←mul_pow,pr] at h
    linarith
  have e : 2*R-(p+s) ≤ 1 := by
    apply le_of_mul_le_mul_left _ rp
    nlinarith only [a2,t,range,sq_nonneg B,mul_nonneg (sub_nonneg.mpr ss) (add_nonneg p0 s0)]
  have t1 : p-s ≤ 2*B := by nlinarith
  have t2 : -(2*B) ≤ p-s := by nlinarith
  have h (z : F) : 0 ≤ unitH z := le_trans (abs_nonneg _) (le_max_right _ _)
  have lead : unitH (a+R+(p+s)) ≤ 4*R := by
    exact max_le (by linarith) (abs_le.mpr ⟨by linarith,by linarith⟩)
  have y : unitH (a-R+(s-p)) ≤ 3*B := by
    exact max_le (by linarith) (abs_le.mpr ⟨by linarith,by linarith⟩)
  have z : unitH (a-R-(s-p)) ≤ 3*B := by
    exact max_le (by linarith) (abs_le.mpr ⟨by linarith,by linarith⟩)
  have w : unitH (a+R-(p+s)) ≤ 1 := by
    exact max_le (by linarith) (abs_le.mpr ⟨by linarith,by linarith⟩)
  have bb : 0<B := by linarith
  have q := mul_le_mul (mul_le_mul (mul_le_mul lead y (h _) (by positivity)) w (h _) (by positivity)) z (h _) (by positivity)
  nlinarith only [q, mul_nonneg rp.le (sq_nonneg B)]

#print axioms upperRadical
end Cyclic88
