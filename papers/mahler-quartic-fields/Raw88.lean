import Rot88b

namespace Cyclic88
set_option maxHeartbeats 3200000
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

def ht4 (u : F) := max 1 (|u|/4)

theorem radicalHeight {R B p s : F} {c d b : ℤ}
    (bp : 1≤B) (range : 64*B^2≤R)
    (p0 : 0≤p) (s0 : 0≤s)
    (pp : p^2=R^2+B*R) (sp : s^2=R^2-B*R)
    (a : F) (nontriv : c≠0 ∨ d≠0) :
    R*B^2 ≤ 576*(ht4 (a+b*R+(c*p+d*s))*ht4 (a-b*R+(c*s-d*p))*
      ht4 (a+b*R-(c*p+d*s))*ht4 (a-b*R-(c*s-d*p))) := by
  have r : 0<R := by nlinarith
  have sum : p^2+s^2=2*R^2 := by linarith
  have pr : (p+s)*(p-s)=2*B*R := by nlinarith
  have a1 : 2*R^2≤(p+s)^2 := by nlinarith [mul_nonneg p0 s0]
  have a2 : (p+s)^2+(p-s)^2=4*R^2 := by nlinarith
  have ss : p+s≤2*R := by nlinarith [sq_nonneg (p-s)]
  have bt : B≤p-s := by
    apply le_of_mul_le_mul_left _ (show 0<p+s by nlinarith)
    nlinarith only [pr,mul_le_mul_of_nonneg_right ss (show 0≤B by linarith)]
  have t : (p-s)^2≤2*B^2 := by
    apply le_of_mul_le_mul_left _ (show 0<2*R^2 by positivity)
    have h := mul_le_mul_of_nonneg_right a1 (sq_nonneg (p-s))
    rw [← mul_pow,pr] at h
    linarith
  have corr : R*(2*R-(p+s))≤B^2 := by
    nlinarith only [a2,t,mul_nonneg (sub_nonneg.mpr ss) (add_nonneg p0 s0)]
  have aux (u : F) : |u|≤4*ht4 u := by
    have e : |u|/4 ≤ ht4 u := le_max_right _ _
    linarith
  exact allFour r bp range p0 s0 ss corr bt sum
    (b:=b) (c:=c) (d:=d) (a:=a)
    ⟨nontriv,le_max_left _ _,le_max_left _ _,le_max_left _ _,le_max_left _ _,
    aux _,aux _,aux _,aux _⟩

#print axioms radicalHeight
#check Cyclic88.radicalHeight
end Cyclic88
