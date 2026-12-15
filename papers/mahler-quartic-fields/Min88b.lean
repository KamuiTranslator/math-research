import Upper88

namespace Cyclic88
set_option maxHeartbeats 2300000
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem actualLine {B R a p s H J L K : F} {b c d : ℤ}
    (r : 0<R) (bp : 1≤B) (range : (192*B)^2≤R)
    (p0 : 0≤p) (s0 : 0≤s) (ss : p+s≤2*R)
    (corr : R*(2*R-(p+s)) ≤ B^2)
    (sum : p^2+s^2=2*R^2)
    (v : Four a R p s b c d H J L K)
    (j : J≤H) (l : L≤H) (k : K≤H)
    (small : H*J*L*K ≤ 36*(R*B^2)) : c=b ∧ d=b := by
  let N := max |(c:F)| |(d:F)|
  have nn : 1≤N := by
    by_contra! bad
    unfold N at bad
    rw [max_lt_iff] at bad
    exact v.nontrivial.elim (fun x => x (intGap bad.1)) (fun x => x (intGap bad.2))
  have big := rms r (circle (c:=(c:F)) (d:=(d:F)) sum).1
    (by linarith only [v.h] : (0:F) ≤ H) v.u1
    (le_trans v.u3 (by linarith only [l])) (le_trans v.u2 (by linarith only [j]))
    (le_trans v.u4 (by linarith only [k]))
  have d1 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le v.j v.l) v.k
  have d2 : (0:F) ≤ J*L*K := by linarith
  have ent : N*(4*(J*L*K))≤(24*B)^2 := by
    apply le_of_mul_le_mul_left _ r
    unfold N
    nlinarith only [small,mul_le_mul_of_nonneg_right big d2]
  have cap : N ≤ (24*B)^2 := by
    nlinarith only [ent,nn,mul_le_mul_of_nonneg_left d1 (show 0≤N by linarith)]
  have jp : 0≤J := by linarith only [v.j]
  have lp : 0≤L := by linarith only [v.l]
  have kp : 0≤K := by linarith only [v.k]
  have h3 : |a-b*R+2*(b:F)*R-(c*p+d*s)|≤4*L := by
    rw [show a-b*R+2*(b:F)*R=a+b*R by ring]
    exact v.u3
  have jt : J≤J*L*K := by nlinarith only [mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le v.l v.k) jp]
  have kt : K≤J*L*K := by nlinarith only [mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le v.j v.l) kp]
  have lt : L≤J*L*K := by nlinarith only [mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le v.j v.k) lp]
  exact nearLine r nn (by linarith : 1≤24*B) (by linarith only [range]) p0 s0 ss
    (by nlinarith only [corr,sq_nonneg B]) sum (le_max_left _ _) (le_max_right _ _) rfl rfl
    cap (by linarith only [d2]) ent (le_trans v.u2 (by linarith only [jt]))
    (le_trans v.u4 (by linarith only [kt])) (le_trans h3 (by linarith only [lt]))

#print axioms actualLine
#check actualLine
end Cyclic88
