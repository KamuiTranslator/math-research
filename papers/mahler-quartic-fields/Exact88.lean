import Pick88
namespace Cyclic88
set_option maxHeartbeats 6000000
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
def measure4 (R p s a : F) (b c d : ℤ) : F :=
    ht4 (a+b*R+(c*p+d*s))*ht4 (a-b*R+(c*s-d*p))*
    ht4 (a+b*R-(c*p+d*s))*ht4 (a-b*R-(c*s-d*p))

def oriented (R p s a : F) (b c d : ℤ) : Prop :=
  let H := ht4 (a+b*R+(c*p+d*s))
  ht4 (a-b*R+(c*s-d*p)) ≤ H ∧ ht4 (a+b*R-(c*p+d*s)) ≤ H ∧
    ht4 (a-b*R-(c*s-d*p)) ≤ H ∧ 0≤b

theorem exactMinimum {R B C p s a h : F} {b c d : ℤ}
    (bp : 4096≤B) (rg : 64*B^2≤R) (cp : 0<C) (dc : R^2=B^2+C^2)
    (p0 : 0≤p) (s0 : 0≤s)
    (pp : p^2=R^2+B*R) (sp : s^2=R^2-B*R)
    (h1 : 1≤h) (h2 : h≤2)
    (np : c≠0 ∨ d≠0) (ori : oriented R p s a b c d)
    (integral : c=b → d=b → 0<b → (h=(b:F) ∨ 2*h≤(b:F)) ∧
        ∃ i : ℤ, a=(b:F)*C+4*(i:F))
    (minimal : measure4 R p s a b c d ≤ lineHeight R (4-h*(R-C)) h (p-s) (2*R-(p+s))) :
    c=b ∧ d=b ∧ (b:F)=h ∧ a=h*C+4 := by
  let D := R-C
  let E := 2*R-(p+s)
  let T := p-s
  have r : 0<R := by nlinarith
  have bb : 0<B := by linarith
  have sum : p^2+s^2=2*R^2 := by linarith
  have pr : (p+s)*(p-s)=2*B*R := by nlinarith
  have a1 : 2*R^2≤(p+s)^2 := by nlinarith [mul_nonneg p0 s0]
  have a2 : (p+s)^2+(p-s)^2=4*R^2 := by nlinarith
  have ss : p+s≤2*R := by nlinarith [sq_nonneg (p-s)]
  have sr : R≤p+s := by nlinarith
  have bt : B≤T := by
    apply le_of_mul_le_mul_left _ (show 0<p+s by linarith)
    unfold T
    nlinarith only [pr,mul_le_mul_of_nonneg_right ss bb.le]
  have tt : T≤2*B := by
    apply le_of_mul_le_mul_left _ (show 0<p+s by linarith)
    unfold T
    nlinarith only [pr,mul_le_mul_of_nonneg_right sr bb.le]
  have ps : p*s=R*C := by
    have sq : (p*s)^2=(R*C)^2 := by
      rw [mul_pow,pp,sp,mul_pow]
      linear_combination R^2*dc
    nlinarith [mul_pos r cp,mul_nonneg p0 s0]
  have dt : D*(R+C)=B^2 := by unfold D; nlinarith
  have dp : 0<D := pos_of_mul_pos_left (by rw [dt]; positivity) (by linarith : 0≤R+C)
  have dr : 64*D≤1 := by
    apply le_of_mul_le_mul_right _ r
    nlinarith only [dt,rg,mul_pos dp cp]
  have td : B^2 ≤ 2*R*D := by
    have g : C≤R := by unfold D at dp; linarith
    nlinarith only [dt,mul_le_mul_of_nonneg_left g dp.le]
  have ep : 0≤E := sub_nonneg.mpr ss
  have ed : 3*E≤2*D := by
    apply le_of_mul_le_mul_right _ r
    have eq : E*(2*R+(p+s))=2*R*D := by unfold E D; nlinarith
    nlinarith only [eq,mul_le_mul_of_nonneg_left sr ep]
  have corr : R*(2*R-(p+s))≤B^2 := by
    change R*E ≤ B^2
    nlinarith only [dt,mul_nonneg dp.le cp.le,
      mul_le_mul_of_nonneg_left (show E≤D by linarith) r.le]
  have rad : (2*R-E)*T=2*B*R := by unfold E T; linarith
  have cmp := actualComparison bp rg h1 h2 dp dr ep ed td bt tt
  have min0 := minimal.trans cmp.1.le
  have lim := competitor (by linarith : 64≤B) rg h1 h2 dp.le dr ep (by linarith) rad
  have cap : 8*(measure4 R p s a b c d)≤5*(R*B^2) := by linarith only [min0,lim.2]
  have aux (x : F) : |x|≤4*ht4 x := by
    have e : |x|/4 ≤ ht4 x := le_max_right _ _
    linarith
  obtain ⟨j,l,k,sign⟩ := ori
  have v : Four a R p s b c d (ht4 (a+b*R+(c*p+d*s))) (ht4 (a-b*R+(c*s-d*p)))
       (ht4 (a+b*R-(c*p+d*s))) (ht4 (a-b*R-(c*s-d*p))) :=
    ⟨np,le_max_left _ _,le_max_left _ _,le_max_left _ _,le_max_left _ _,
    aux _,aux _,aux _,aux _⟩
  obtain ⟨x,y⟩ := actualTight r (by linarith) rg p0 s0 ss corr sum v j l k cap
  obtain ⟨kk,i,ii⟩ := integral x y (by omega)
  have big := rms r (circle (c:=(c:F)) (d:=(d:F)) sum).1
    (by linarith only [v.h]) v.u1 (le_trans v.u3 (by linarith only [l]))
    (le_trans v.u2 (by linarith only [j])) (le_trans v.u4 (by linarith only [k]))
  rw [x,y] at big min0 minimal
  have nb : 0≤(b:F) := by exact_mod_cast sign
  rw [abs_of_nonneg nb,max_self] at big
  let w := a-(b:F)*R
  have a' : a+(b:F)*R+((b:F)*p+(b:F)*s)=w+b*(4*R-E) := by unfold w E; ring
  rw [a'] at big
  have lm : measure4 R p s a b b b = lineHeight R w b T E := by
    unfold measure4 lineHeight
    rw [a',show a+(b:F)*R-((b:F)*p+(b:F)*s)=w+b*E by unfold w E; ring,
        show a-(b:F)*R+((b:F)*s-(b:F)*p)=w-b*T by unfold w T; ring,
        show a-(b:F)*R-((b:F)*s-(b:F)*p)=w+b*T by unfold w T; ring]
  rw [lm] at min0 minimal
  have atI : w=4*(i:F)-b*D := by unfold w D; linarith only [ii]
  obtain ⟨kh,f⟩ := threeChoices bp rg h1 h2 kk dp.le dr ep (by linarith) rad atI big min0
  refine ⟨x,y,kh,?_⟩
  rw [kh] at ii atI minimal
  rcases f with u|u|u
  · rw [u] at atI
    push_cast at atI
    rw [show w= -4-h*D by linarith only [atI]] at minimal
    exact (not_le_of_gt cmp.2 minimal).elim
  · rw [u] at atI
    push_cast at atI
    rw [show w= -h*D by linarith only [atI]] at minimal
    exact (not_le_of_gt cmp.1 minimal).elim
  · rw [u] at ii
    push_cast at ii
    linarith only [ii]
#print axioms exactMinimum
#check exactMinimum
end Cyclic88
