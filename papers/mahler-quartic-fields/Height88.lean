import Three88

namespace Cyclic88
set_option maxHeartbeats 2500000
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem intGap {z : ℤ} (h : |(z : F)| < 1) : z = 0 := by
  rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt] at h
  have h' := abs_lt.mp h
  omega

theorem castLock {c d b : ℤ}
    (z : |(c:F)^2+(d:F)^2-2*(b:F)^2| < 1)
    (l : |(c:F)+(d:F)-2*(b:F)| < 1) : c=b ∧ d=b := by
  apply lock
  · apply sub_eq_zero.mp
    apply intGap (F:=F)
    push_cast
    exact z
  · apply sub_eq_zero.mp
    apply intGap (F:=F)
    push_cast
    exact l

theorem smallHeight {R B N E J K L H : F}
    (rr : 0<R) (nn : 1≤N) (h : R*N ≤ 4*H)
    (j : 1≤J) (k : 1≤K) (l : 1≤L) (edef : E=4*(J*K*L))
    (small : 576*(H*J*K*L)<R*B^2) :
    N ≤ B^2 ∧ 0≤E ∧ N*E ≤ B^2 ∧ 4*J≤E ∧ 4*K≤E ∧ 4*L≤E := by
  have jp : 0 ≤ J := by linarith
  have kp : 0 ≤ K := by linarith
  have lp : 0 ≤ L := by linarith
  have e := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le j k) l
  have t : N*E ≤ B^2 := by
    apply le_of_mul_le_mul_left _ rr
    rw [edef]
    have hh := mul_le_mul_of_nonneg_right h (by positivity : (0:F) ≤ J*K*L)
    nlinarith only [small,hh, mul_pos rr (show 0<B^2 by
      have hp := mul_pos rr (show 0<N by linarith)
      have hpos : 0<H := by linarith
      exact pos_of_mul_pos_right (lt_trans (by positivity) small) rr.le)]
  have jk := mul_le_mul_of_nonneg_left k jp
  have kj := mul_le_mul_of_nonneg_right j kp
  have jkl := mul_le_mul_of_nonneg_left l (mul_nonneg jp kp)
  have ljk := mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le j k) lp
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_left (show 1≤E by linarith) (by linarith : 0≤N)],
    by linarith, t, by linarith, by linarith, by linarith⟩

theorem finishProd {R B H J K L : F}
    (r : 0<R) (b : 1≤B) (h : R≤4*H) (j : 1≤J) (k : 1≤K) (l : 1≤L)
    (cc : (B≤12*J ∧ B≤12*K) ∨ (B≤12*J ∧ B≤12*L) ∨ (B≤12*K ∧ B≤12*L)) :
    R*B^2 ≤ 576*(H*J*K*L) := by
  have bp : 0≤B := by linarith
  have jp : 0 ≤ J := by linarith
  have kp : 0 ≤ K := by linarith
  have lp : 0 ≤ L := by linarith
  have h' : B^2 ≤ 144*(J*K*L) := by
    rcases cc with ⟨a,q⟩|⟨a,q⟩|⟨a,q⟩
    · nlinarith only [mul_le_mul a q bp (by positivity),
        mul_le_mul_of_nonneg_left l (mul_nonneg jp kp)]
    · nlinarith only [mul_le_mul a q bp (by positivity),
        mul_le_mul_of_nonneg_left k (mul_nonneg jp lp)]
    · nlinarith only [mul_le_mul a q bp (by positivity),
        mul_le_mul_of_nonneg_left j (mul_nonneg kp lp)]
  nlinarith only [mul_le_mul h h' (sq_nonneg _) (by linarith)]
#print axioms castLock
#print axioms smallHeight
#print axioms finishProd
end Cyclic88
