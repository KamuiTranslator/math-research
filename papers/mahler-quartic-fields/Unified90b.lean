import Value88
namespace Cyclic88
set_option maxHeartbeats 4800000
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem valueBoth {R B C p s : F} {g : ℤ}
    (b : 4096≤B) (rg : 64*B^2≤R) (c : 0<C) (dc : R^2=B^2+C^2)
    (p0 : 0≤p) (s0 : 0≤s) (pr : p^2=R^2+B*R) (sr : s^2=R^2-B*R)
    (gg : g=1 ∨ g=2) :
    let h := (g:F)
    let E := 2*R-(p+s)
    let D := R-C
    let M := measure4 R p s (h*C+4) g g g
    64*M=(4*h*R+4-h*E-h*D)*(h^2*B^2-16+8*h*D) ∧
      h*R*(h^2*B^2-16)≤16*M ∧ 16*M≤h^3*R*B^2 := by
  let h := (g:F)
  let E := 2*R-(p+s)
  let D := R-C
  let M := measure4 R p s (h*C+4) g g g
  have h1 : 1≤h := by unfold h; exact_mod_cast (show 1≤g by omega)
  have h2 : h≤2 := by unfold h; exact_mod_cast (show g≤2 by omega)
  have hp : 0<h := by linarith
  have r : 4096≤R := by nlinarith
  have rp : 0<R := by linarith
  have bp : 0<B := by linarith
  have ps : p*s=R*C := by
    have sq : (p*s)^2=(R*C)^2 := by
      rw [mul_pow,pr,sr,mul_pow]
      linear_combination R^2*dc
    nlinarith [mul_pos rp c,mul_nonneg p0 s0]
  have dt : D*(R+C)=B^2 := by unfold D; nlinarith only [dc]
  have dp : 0<D := pos_of_mul_pos_left (by rw [dt]; positivity) (by linarith : 0≤R+C)
  have dr : 64*D≤1 := by
    apply le_of_mul_le_mul_right _ rp
    nlinarith only [dt,rg,mul_pos dp c]
  have ss : p+s≤2*R := by nlinarith only [sq_nonneg (p-s),pr,sr,rp,p0,s0]
  have ep : 0≤E := sub_nonneg.mpr ss
  have ed : E≤D := by
    apply le_of_mul_le_mul_right _ rp
    have eq : E*(2*R+(p+s))=2*R*D := by unfold E D; nlinarith only [pr,sr,ps]
    nlinarith only [eq,mul_nonneg (add_nonneg p0 s0) ep]
  have bt : B≤p-s := by
    apply le_of_mul_le_mul_left _ (show 0<p+s by nlinarith)
    nlinarith only [pr,sr,mul_le_mul_of_nonneg_right ss bp.le]
  have ht : B ≤ h*(p-s) := by nlinarith only [bt,h1,b]
  have hg : 4096 ≤ h*R := by nlinarith only [r,h1]
  have hE : 0≤h*E := mul_nonneg hp.le ep
  have hD : 0≤h*D := mul_nonneg hp.le dp.le
  have hED : h*E≤h*D := mul_le_mul_of_nonneg_left ed hp.le
  have hD' : 32*(h*D)≤1 := by nlinarith only [dr,dp,h2]
  have bound : h^2*B^2≤h*R := by
    have he : h^2≤4 := by nlinarith only [h1,h2]
    nlinarith only [b,rg,h1,r,mul_le_mul_of_nonneg_right he (sq_nonneg B)]
  have lo : 4096≤h^2*B^2 := by
    have he : 1≤h^2 := by nlinarith only [h1,h2]
    nlinarith only [b,mul_le_mul_of_nonneg_right he (sq_nonneg B)]
  have val : M=lineHeight R (4-h*D) h (p-s) E := by
    unfold M measure4 lineHeight h E D
    ring_nf
  have x := scaledLine (w:=4-h*D) (h:=h) (T:=p-s) (E:=E) (R:=R)
    (by linarith) (by linarith) (by linarith)
  have center : ht4 (4-h*D+h*E)=1 := by
    have j := abs_le.mpr (show -4≤4-h*D+h*E ∧ 4-h*D+h*E≤4 by constructor <;> linarith)
    exact max_eq_left (by linarith)
  have t : h^2*(p-s)^2-(4-h*D)^2=h^2*B^2-16+8*h*D := by
    have z : (p-s)^2-D^2=B^2 := by unfold D; nlinarith only [dc,pr,sr,ps]
    linear_combination h^2*z
  rw [←val,center,t,mul_one,show 4-h*D+h*(4*R-E)=4*h*R+4-h*E-h*D by ring] at x
  refine ⟨x,?_,?_⟩
  · have u := mul_le_mul (by linarith : 4*h*R≤4*h*R+4-h*E-h*D)
      (by linarith : h^2*B^2-16≤h^2*B^2-16+8*h*D)
      (by linarith : 0≤h^2*B^2-16) (by linarith)
    linarith only [x,u]
  · have u := mul_le_mul (by linarith : 4*h*R+4-h*E-h*D≤4*h*R+4)
      (by linarith : h^2*B^2-16+8*h*D≤h^2*B^2-15)
      (by linarith : 0≤h^2*B^2-16+8*h*D) (by linarith)
    linarith only [x,u,bound,hg]

theorem exactOrbitBound {B R p s : F} {C g : ℤ}
    (bp : 4096≤B) (rg : 64*B^2≤R) (cp : 0<C) (dc : R^2=B^2+(C:F)^2)
    (p0 : 0≤p) (s0 : 0≤s) (pr : p^2=R^2+B*R) (sr : s^2=R^2-B*R)
    (gg : g=1 ∨ g=2) (odd : C%2=1) :
    let H := measure4 R p s ((g*C+4:ℤ):F) g g g
    let h := (g:F)
    let E := 2*R-(p+s)
    let D := R-(C:F)
    ppw g C (g*C+4) g g g ∧ g≠0 ∧
    (∀ a b c d : ℤ, ppw g C a b c d → (c≠0 ∨ d≠0) →
      (H < measure4 R p s (a:F) b c d ∨
        (H = measure4 R p s (a:F) b c d ∧ sameOrbit g C a b c d))) ∧
    64*H=(4*h*R+4-h*E-h*D)*(h^2*B^2-16+8*h*D) ∧
    0 ≤ h^3*R*B^2 - 16*H ∧ h^3*R*B^2 - 16*H ≤ 32*R := by
  intro H h E D
  refine ⟨ppwPlus gg odd,by omega,fun _ _ _ _ la nz =>
    latticeMin bp rg cp dc p0 s0 pr sr la nz,?_⟩
  have c : (0:F)<C := by exact_mod_cast cp
  obtain ⟨he,hl,hu⟩ := valueBoth bp rg c dc p0 s0 pr sr gg
  have bh : (g:F)≤2 := by exact_mod_cast (by omega : g≤2)
  have rp : 0≤R := by nlinarith only [rg,sq_nonneg B]
  unfold H h E D
  push_cast
  refine ⟨he,sub_nonneg.mpr hu,?_⟩
  linarith only [hl,mul_le_mul_of_nonneg_right bh rp]
#print axioms valueBoth
#print axioms exactOrbitBound
#check exactOrbitBound
end Cyclic88
