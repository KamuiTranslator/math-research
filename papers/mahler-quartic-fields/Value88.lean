import Orbit88
namespace Cyclic88
set_option maxHeartbeats 4800000
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem exactValue {R B C p s : F}
    (b : 4096≤B) (rg : 64*B^2≤R) (c : 0<C) (dc : R^2=B^2+C^2)
    (p0 : 0≤p) (s0 : 0≤s) (pr : p^2=R^2+B*R) (sr : s^2=R^2-B*R) :
    let E := 2*R-(p+s)
    let D := R-C
    let M := measure4 R p s (C+4) 1 1 1
    64*M=(4*R+4-E-D)*(B^2-16+8*D) ∧ R*(B^2-16)≤16*M ∧ 16*M≤(R+10)*(B^2-16) := by
  let E := 2*R-(p+s)
  let D := R-C
  let M := measure4 R p s (C+4) 1 1 1
  have r : 4096≤R := by nlinarith
  have rp : 0<R := by linarith
  have bp : 0<B := by linarith
  have ps : p*s=R*C := by
    have sq : (p*s)^2=(R*C)^2 := by
      rw [mul_pow,pr,sr,mul_pow]
      linear_combination R^2*dc
    nlinarith [mul_pos rp c,mul_nonneg p0 s0]
  have dt : D*(R+C)=B^2 := by unfold D; nlinarith
  have dp : 0<D := pos_of_mul_pos_left (by rw [dt]; positivity) (by linarith : 0≤R+C)
  have dr : 64*D≤1 := by
    apply le_of_mul_le_mul_right _ rp
    nlinarith only [dt,rg,mul_pos dp c]
  have ss : p+s≤2*R := by nlinarith [sq_nonneg (p-s)]
  have ep : 0≤E := sub_nonneg.mpr ss
  have ed : E≤D := by
    apply le_of_mul_le_mul_right _ rp
    have eq : E*(2*R+(p+s))=2*R*D := by unfold E D; nlinarith
    nlinarith only [eq,mul_nonneg (add_nonneg p0 s0) ep]
  have bt : B≤p-s := by
    apply le_of_mul_le_mul_left _ (show 0<p+s by nlinarith)
    nlinarith only [pr,sr,mul_le_mul_of_nonneg_right ss bp.le]
  have val : M=lineHeight R (4-D) 1 (p-s) E := by
    unfold M measure4 lineHeight E D
    push_cast
    ring_nf
  have x := scaledLine (w:=4-D) (h:=1) (T:=p-s) (E:=E) (R:=R)
    (by linarith) (by linarith) (by linarith)
  have center : ht4 (4-D+1*E)=1 := by
    have j := abs_le.mpr (show -4≤4-D+1*E ∧ 4-D+1*E≤4 by constructor <;> linarith)
    exact max_eq_left (by linarith)
  have t : 1^2*(p-s)^2-(4-D)^2=B^2-16+8*D := by
    unfold D
    nlinarith
  rw [←val,center,t,mul_one,show 4-D+1*(4*R-E)=4*R+4-E-D by ring] at x
  refine ⟨x,?_,?_⟩
  · have u := mul_le_mul (by linarith : 4*R≤4*R+4-E-D)
      (by linarith : B^2-16≤B^2-16+8*D)
      (by nlinarith : 0≤B^2-16) (by linarith)
    nlinarith only [x,u]
  · have u := mul_le_mul_of_nonneg_right (show 4*R+4-E-D≤4*R+4 by linarith)
      (show 0≤B^2-16+8*D by nlinarith)
    nlinarith only [x,u,dt,mul_pos dp c,dr,b]
#print axioms exactValue
#check exactValue
end Cyclic88
