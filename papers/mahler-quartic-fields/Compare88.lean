import Min88b
namespace Cyclic88
set_option maxHeartbeats 2500000
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
-- z = B^2, e = h*(R-C-E), D0 = R-C, u = A-4, v = Q-X.
-- No lower bound on D0 except the one coming from the radicals.
theorem compareMinus {z R e D0 u v X : F}
    (z0 : 4096 ≤ z) (r0 : 0<R) (t : z ≤ 2*R*D0) (pos : 0<D0)
    (large : 2*R ≤ u) (u8 : 8≤u) (vbig : z≤2*v) (x : X≤16*D0)
    (fee : D0≤3*e) :
    (u+8)*(v+2*X)<u*v*(1+e/4) := by
  have vp : 0<v := by linarith
  have up : 0<u := by linarith
  have hut : z ≤ u*D0 := le_trans t (by nlinarith only [mul_le_mul_of_nonneg_right large pos.le])
  have az : (4096:F) ≤ u*D0 := z0.trans hut
  have vz : (2048:F) ≤ v := by linarith only [z0,vbig]
  have a : 8*v ≤ (u*v*D0)/512 := by
    linarith only [mul_le_mul_of_nonneg_right az vp.le]
  have b : (u+8)*(2*X) ≤ (u*v*D0)/32 := by
    have b1 : (u+8)*(2*X) ≤ 2*u*(32*D0) := by
      have q := mul_le_mul_of_nonneg_left x (show 0≤u+8 by linarith)
      nlinarith only [q,mul_le_mul_of_nonneg_right u8 pos.le]
    nlinarith only [b1,mul_le_mul_of_nonneg_right vz (mul_nonneg up.le pos.le)]
  have c' := mul_le_mul_of_nonneg_left fee (mul_nonneg up.le vp.le)
  linarith only [a,b,c',mul_pos (mul_pos up vp) pos]

-- v=Q-X and at the middle candidate the quadratic factor is Q+16.
theorem compareZero {z R A Q X : F}
    (r : 0<R) (lo : 3*R≤A) (small : 10*z≤R)
    (v : Q+16≤16*z) (x : X≤1) :
    (A+4)*(Q+X)<A*(Q+16) := by
  have ap : 0≤A := by linarith
  nlinarith only [r,lo,small,v,x,mul_le_mul_of_nonneg_left x ap]

-- Exact expressions on the three candidate branches when both outside factors exceed 1.
theorem splitJ {h D0 T : F} :
    h^2*T^2-(4-h*D0)^2 = (h^2*T^2-16-h^2*D0^2)+8*h*D0 ∧
    h^2*T^2-(-4-h*D0)^2 = (h^2*T^2-16-h^2*D0^2)-8*h*D0 := by
  constructor <;> ring
#print axioms compareMinus
#print axioms compareZero
#print axioms splitJ
end Cyclic88
