import Height88

namespace Cyclic88
set_option maxHeartbeats 3200000
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem nearLine {B R N p s U V w E : F} {c d b : ℤ}
    (r : 0<R) (n : 1≤N) (bp : 1≤B) (range : 64*B^2≤R)
    (p0 : 0≤p) (s0 : 0≤s) (ss : p+s≤2*R)
    (corr : R*(2*R-(p+s)) ≤ B^2)
    (sum : p^2+s^2=2*R^2)
    (cn : |(c:F)|≤N) (dn : |(d:F)|≤N)
    (hu : U=(c:F)*p+(d:F)*s) (hv : V=(c:F)*s-(d:F)*p)
    (cap : N≤B^2) (ep : 0≤E) (ne : N*E≤B^2)
    (sm1 : |w+V|≤E) (sm2 : |w-V|≤E) (sm3 : |w+2*(b:F)*R-U|≤E) :
    c=b ∧ d=b := by
  have np : 0≤N := by linarith
  have er : E≤N*R := by
    have er' : E≤B^2 := by nlinarith only [ne,mul_le_mul_of_nonneg_right n ep]
    nlinarith only [er',range,mul_le_mul_of_nonneg_right n r.le]
  have uu : |U| ≤ 2*N*R := by
    rw [hu]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul,abs_mul,abs_of_nonneg p0,abs_of_nonneg s0]
    nlinarith only [mul_le_mul_of_nonneg_right cn p0,mul_le_mul_of_nonneg_right dn s0,
                    mul_le_mul_of_nonneg_left ss np]
  rw [abs_le] at sm1 sm2 sm3
  have g : |V| ≤ E := abs_le.mpr ⟨by linarith only [sm1,sm2],by linarith only [sm1,sm2]⟩
  have f : |U-2*(b:F)*R| ≤ 2*E := abs_le.mpr
    ⟨by linarith only [sm1,sm2,sm3],by linarith only [sm1,sm2,sm3]⟩
  have q : |(b:F)| ≤ 2*N := by
    apply le_of_mul_le_mul_right _ r
    rw [←abs_of_pos r,←abs_mul,abs_of_pos r,abs_le]
    rw [abs_le] at f uu
    constructor <;> linarith only [f,uu,er]
  have plus : |U+2*(b:F)*R| ≤ 8*N*R := by
    apply le_trans (abs_add_le _ _)
    rw [abs_mul,abs_mul,abs_of_pos r,abs_of_pos (by norm_num : (0:F)<2)]
    nlinarith only [uu,mul_le_mul_of_nonneg_right q r.le,mul_nonneg np r.le]
  have s' : |p+s| ≤ 2*R := by rw [abs_of_nonneg (add_nonneg p0 s0)]; exact ss
  have t' : |p-s| ≤ 2*R := abs_le.mpr ⟨by linarith only [ss,p0],by linarith only [ss,s0]⟩
  have hh : R*|p+s-2*R| ≤ B^2 := by
    rw [abs_of_nonpos (by linarith only [ss]),neg_sub]
    exact corr
  obtain ⟨u',v'⟩ := circle (c:=(c:F)) (d:=(d:F)) sum
  rw [← hu,← hv] at u' v'
  have eq := forceGap (z:=(c:F)^2+(d:F)^2-2*(b:F)^2) (l:=(c:F)+(d:F)-2*(b:F))
    r n bp range cap ep ne f g plus s' t' q hh
    (by linear_combination -u') (by linear_combination -v')
  exact castLock eq.1 eq.2

#print axioms nearLine
end Cyclic88
