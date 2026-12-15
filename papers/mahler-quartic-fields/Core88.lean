import Line88

namespace Cyclic88
set_option maxHeartbeats 3000000
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem lowerOrdered {B R N p s U V w J K L H : F} {c d b : ℤ}
    (r : 0<R) (n : 1≤N) (bp : 1≤B) (range : 64*B^2≤R)
    (p0 : 0≤p) (s0 : 0≤s) (ss : p+s≤2*R)
    (corr : R*(2*R-(p+s)) ≤ B^2) (bt : B≤p-s)
    (sum : p^2+s^2=2*R^2)
    (nn : N=max |(c:F)| |(d:F)|)
    (hu : U=(c:F)*p+(d:F)*s) (hv : V=(c:F)*s-(d:F)*p)
    (h : R*N ≤ 4*H) (j : 1≤J) (k : 1≤K) (l : 1≤L)
    (sm1 : |w+V|≤4*J) (sm2 : |w-V|≤4*K) (sm3 : |w+2*(b:F)*R-U|≤4*L) :
    R*B^2 ≤ 576*(H*J*K*L) := by
  by_contra! small
  obtain ⟨cap,ep,ne,e1,e2,e3⟩ := smallHeight (E:=4*(J*K*L)) r n h j k l rfl small
  obtain ⟨c',d'⟩ := nearLine r n bp range p0 s0 ss corr sum
    (by rw [nn]; exact le_max_left _ _) (by rw [nn];exact le_max_right _ _) hu hv cap ep ne
    (le_trans sm1 e1) (le_trans sm2 e2) (le_trans sm3 e3)
  subst c
  subst d
  rw [max_self] at nn
  have np : 1 ≤ |(b:F)| := nn ▸ n
  have eb : 64*(2*R-(p+s)) ≤ B := by
    apply le_of_mul_le_mul_left _ r
    nlinarith only [corr,range,mul_le_mul_of_nonneg_left bp r.le]
  have big := three (w:=w) bp bt np (sub_nonneg.mpr ss) eb
  have hc : w-V=w+(b:F)*(p-s) := by rw [hv];ring
  have hd : w+V=w-(b:F)*(p-s) := by rw [hv];ring
  have he : w+2*(b:F)*R-U=w+(b:F)*(2*R-(p+s)) := by rw [hu];ring
  rw [hd] at sm1
  rw [hc] at sm2
  rw [he] at sm3
  apply not_le_of_gt small
  refine finishProd r bp (by nlinarith only [h,mul_le_mul_of_nonneg_left n r.le]) j k l ?_
  dsimp at big
  rcases big with ⟨a,q⟩|⟨a,q⟩|⟨a,q⟩
  · exact .inl ⟨by linarith only [q,sm1],by linarith only [a,sm2]⟩
  · exact .inr (.inr ⟨by linarith only [a,sm2],by linarith only [q,sm3]⟩)
  · exact .inr (.inl ⟨by linarith only [a,sm1],by linarith only [q,sm3]⟩)

theorem rms {a R b c d U V H : F} (r : 0<R)
    (e : U^2+V^2=2*R^2*(c^2+d^2))
    (hp : 0≤H)
    (h1 : |a+b*R+U|≤4*H) (h2 : |a+b*R-U|≤4*H)
    (h3 : |a-b*R+V|≤4*H) (h4 : |a-b*R-V|≤4*H) :
    R*(max |c| |d|) ≤ 4*H := by
  have aux {t : F} (ht : |t|≤4*H) : t^2 ≤ (4*H)^2 := by
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ht _
  have eq : (a+b*R+U)^2+(a+b*R-U)^2+(a-b*R+V)^2+(a-b*R-V)^2 =
      4*(a^2+R^2*(b^2+c^2+d^2)) := by linear_combination 2*e
  have z : (R*max |c| |d|)^2 ≤ (4*H)^2 := by
    have q1 := sq_nonneg (R*b)
    have q2 := sq_nonneg (R*c)
    have q3 := sq_nonneg (R*d)
    have q4 := sq_nonneg a
    rcases le_total |c| |d| with x|x
    · rw [max_eq_right x,mul_pow,sq_abs]
      nlinarith only [q1,q2,q4,eq,aux h1,aux h2,aux h3,aux h4]
    · rw [max_eq_left x,mul_pow,sq_abs]
      nlinarith only [q1,q3,q4,eq,aux h1,aux h2,aux h3,aux h4]
  nlinarith only [hp,z]
#print axioms lowerOrdered
#print axioms rms
end Cyclic88
