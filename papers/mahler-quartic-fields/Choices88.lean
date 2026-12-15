import Center88
namespace Cyclic88
set_option maxHeartbeats 4000000
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem threeChoices {w k h B R T D E : F} {i : ℤ}
    (bp : 4096≤B) (rg : 64*B^2≤R)
    (h1 : 1≤h) (h2 : h≤2) (kk : h=k ∨ 2*h≤k)
    (d : 0≤D) (d' : 64*D≤1) (e : 0≤E) (e' : E≤D)
    (rad : (2*R-E)*T=2*B*R) (atI : w = 4*(i:F)-k*D)
    (big : R*k≤4*ht4 (w+k*(4*R-E)))
    (minim : lineHeight R w k T E ≤ lineHeight R (-h*D) h T E) :
    k=h ∧ (i = -1 ∨ i = 0 ∨ i = 1) := by
  have p := competitor (by linarith : 64≤B) rg h1 h2 d d' e e' rad
  have b : 0<B := by linarith
  have r : 0<R := by nlinarith
  have k1 : 1≤k := by rcases kk with q|q <;> linarith
  have kp : 0<k := by linarith
  let H := ht4 (w+k*(4*R-E))
  let J := ht4 (w-k*T)
  let K := ht4 (w+k*T)
  let L := ht4 (w+k*E)
  have hj : 1≤J := le_max_left _ _
  have hk : 1≤K := le_max_left _ _
  have hl : 1≤L := le_max_left _ _
  have hjp : 0≤J := by linarith
  have hkp : 0≤K := by linarith
  have hlp : 0≤L := by linarith
  have upper : 8*(H*J*L*K)≤5*(R*B^2) := by
    change H*J*L*K ≤ _ at minim
    linarith only [minim,p.2]
  have b1 : 160*(H*J*L*K) ≤ 11*h^3*(R*B^2) := by
    change H*J*L*K ≤ _ at minim
    linarith only [minim,p.1]
  have small : 4*(J*L*K)≤10*B^2 := by
    apply le_of_mul_le_mul_left _ r
    change R*k≤4*H at big
    have b0 : R≤4*H := by nlinarith only [big,mul_le_mul_of_nonneg_left k1 r.le]
    nlinarith only [upper,mul_le_mul_of_nonneg_right b0 (show 0≤J*L*K by positivity)]
  have abs4 (x : F) : |x| ≤ 4*ht4 x := by
    have t : |x|/4≤ht4 x := le_max_right _ _
    linarith
  have sw : |w| ≤ 10*B^2 := by
    have bj : |w-k*T|≤4*J := abs4 _
    have bk : |w+k*T|≤4*K := abs4 _
    have jj : J≤J*L*K := by nlinarith only [mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hl hk) hjp]
    have k' : K≤J*L*K := by nlinarith only [mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hj hl) hkp]
    rw [abs_le] at bj bk ⊢
    constructor <;> linarith
  have lower : 19*(R*k) ≤ 20*H := by
    have t0 : w+k*(4*R-E) ≤ 4*H := (le_abs_self _).trans (abs4 _)
    have t1 : 50*B^2 ≤ k*(R-5*E) := by
      have qr : 50*B^2 ≤ R-5*E := by nlinarith
      nlinarith only [qr,mul_le_mul_of_nonneg_right k1
        (show 0≤R-5*E by nlinarith only [qr,sq_nonneg B])]
    nlinarith only [t1,t0,(abs_le.mp sw).1]
  have kB : 4096≤k*B := by nlinarith only [bp,mul_le_mul_of_nonneg_right k1 b.le]
  have tb : B≤T := by
    apply le_of_mul_le_mul_left _ (show 0<2*R-E by nlinarith)
    nlinarith only [rad,mul_nonneg e b.le]
  obtain ⟨a1,a2⟩ := sideControl (w:=w) kB (mul_le_mul_of_nonneg_left tb kp.le)
  have bound : 19*k^3*(16*J*K*L)≤22*h^3*(k*B)^2 := by
    apply le_of_mul_le_mul_left _ r
    have h' := mul_le_mul_of_nonneg_right lower (show 0≤J*L*K by positivity)
    have f : 19*R*k*(16*J*K*L)≤22*h^3*(R*B^2) := by nlinarith only [h',b1]
    nlinarith only [mul_le_mul_of_nonneg_right f (sq_nonneg k)]
  have ee : |w| ≤ 4*L + k*B/1000 := by
    have al : |w+k*E|≤4*L := abs4 _
    have we : k*E≤k*B/1000 := by
      nlinarith only [mul_le_mul_of_nonneg_left (show 1000*E≤B by linarith) kp.le]
    rw [abs_le] at al ⊢
    constructor <;> linarith [mul_nonneg kp.le e]
  obtain ⟨kh,t⟩ := selectCenter kB h1 kk a1 a2 ee hl bound
  have ii : |w+k*E|<5 := lt_of_le_of_lt (abs4 _) t
  have cut : -(2:F) < (i:F) ∧ (i:F) < 2 := by
    have ki : k*(D-E)≤1 := by nlinarith [mul_le_mul_of_nonneg_right (show k≤2 by linarith) d]
    rw [abs_lt] at ii
    constructor <;> linarith [mul_nonneg kp.le (sub_nonneg.mpr e')]
  have lt : (-2:ℤ)<i ∧ i<2 := by exact_mod_cast cut
  exact ⟨kh,by omega⟩
#print axioms threeChoices
#check threeChoices
end Cyclic88
