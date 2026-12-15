import Compare88
namespace Cyclic88
set_option maxHeartbeats 3200000
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
-- At product <= 5/8 RB² the allowed coordinate error is ten times the old bound.
theorem forceTight {R N B E U V b S T z l : F}
    (r : 0<R) (n : 1≤N) (p : 1≤B) (range : 64*B^2≤R)
    (cap : N ≤ 10*B^2) (e : 0≤E) (budget : N*E ≤ 10*B^2)
    (f : |U-2*b*R| ≤ 2*E) (g : |V| ≤ E)
    (large : |U+2*b*R| ≤ 5*N*R)
    (s : |S| ≤ 2*R) (t : |T| ≤ 2*R) (q : |b| ≤ 2*N)
    (corr : R*|S-2*R| ≤ B^2)
    (id : 2*R^2*z=(U-2*b*R)*(U+2*b*R)+V^2)
    (lin : 2*R^2*l=S*(U-2*b*R)-T*V+2*R*b*(S-2*R)) :
    |z|<1 ∧ |l|<1 := by
  have er : E ≤ 10*B^2 := le_trans (by nlinarith : E ≤ N*E) budget
  have bp : 0 ≤ B^2 := sq_nonneg B
  have np : 0 ≤ N := by linarith
  have rr : 0 < 2*R^2 := by positivity
  have e2 : E^2 ≤ R*(10*B^2) := by
    rw [sq];exact mul_le_mul (by linarith) er e r.le
  have bw : B^2 * R ≤ R^2 / 64 := by
    nlinarith only [mul_le_mul_of_nonneg_right range r.le]
  constructor
  · apply lt_of_mul_lt_mul_left _ rr.le
    rw [←abs_of_pos rr,←abs_mul,id,mul_one,abs_of_pos rr]
    apply lt_of_le_of_lt (abs_add_le _ _)
    rw [abs_mul,abs_of_nonneg (sq_nonneg V)]
    have x := mul_le_mul f large (abs_nonneg _) (by positivity)
    have y : V^2 ≤ E^2 := by nlinarith [sq_abs V, mul_self_le_mul_self (abs_nonneg _) g]
    nlinarith only [x,y,e2,mul_le_mul_of_nonneg_right budget r.le,bw,sq_pos_of_pos r]
  · apply lt_of_mul_lt_mul_left _ rr.le
    rw [←abs_of_pos rr,←abs_mul,lin,mul_one,abs_of_pos rr]
    refine lt_of_le_of_lt (abs_add_le _ _) ?_
    have a : |S*(U-2*b*R)-T*V| ≤ 2*R*(2*E)+2*R*E := by
      apply le_trans (abs_sub _ _)
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul s f (abs_nonneg _) (by positivity)) (mul_le_mul t g (abs_nonneg _) (by positivity))
    have d : |2*R*b*(S-2*R)| ≤ 40*B^2*B^2 := by
      rw [abs_mul,abs_mul,abs_of_pos (show 0<2*R by positivity)]
      have y := mul_le_mul (show |b| ≤ 20*B^2 by linarith) corr
          (mul_nonneg r.le (abs_nonneg _)) (by positivity)
      nlinarith only [y]
    nlinarith only [a,d,mul_le_mul_of_nonneg_right er r.le,bw,mul_le_mul_of_nonneg_right range bp,sq_pos_of_pos r]

theorem nearTight {B R N p s U V w E : F} {c d b : ℤ}
    (r : 0<R) (n : 1≤N) (bp : 1≤B) (range : 64*B^2≤R)
    (p0 : 0≤p) (s0 : 0≤s) (ss : p+s≤2*R)
    (corr : R*(2*R-(p+s)) ≤ B^2)
    (sum : p^2+s^2=2*R^2)
    (cn : |(c:F)|≤N) (dn : |(d:F)|≤N)
    (hu : U=(c:F)*p+(d:F)*s) (hv : V=(c:F)*s-(d:F)*p)
    (cap : N≤10*B^2) (ep : 0≤E) (ne : N*E≤10*B^2)
    (sm1 : |w+V|≤E) (sm2 : |w-V|≤E) (sm3 : |w+2*(b:F)*R-U|≤E) :
    c=b ∧ d=b := by
  have np : 0≤N := by linarith
  have er : 4*E≤N*R := by
    have er' : E≤10*B^2 := by nlinarith only [ne,mul_le_mul_of_nonneg_right n ep]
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
  have q : |(b:F)| ≤ 5*N/4 := by
    apply le_of_mul_le_mul_right _ r
    rw [←abs_of_pos r,←abs_mul,abs_of_pos r,abs_le]
    rw [abs_le] at f uu
    constructor <;> linarith only [f,uu,er]
  have plus : |U+2*(b:F)*R| ≤ 5*N*R := by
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
  have eq := forceTight (z:=(c:F)^2+(d:F)^2-2*(b:F)^2) (l:=(c:F)+(d:F)-2*(b:F))
    r n bp range cap ep ne f g plus s' t' (by linarith only [q,n]) hh
    (by linear_combination -u') (by linear_combination -v')
  exact castLock eq.1 eq.2

theorem actualTight {B R a p s H J L K : F} {b c d : ℤ}
    (r : 0<R) (bp : 1≤B) (range : 64*B^2≤R)
    (p0 : 0≤p) (s0 : 0≤s) (ss : p+s≤2*R)
    (corr : R*(2*R-(p+s)) ≤ B^2)
    (sum : p^2+s^2=2*R^2)
    (v : Four a R p s b c d H J L K)
    (j : J≤H) (l : L≤H) (k : K≤H)
    (small : 8*(H*J*L*K) ≤ 5*(R*B^2)) : c=b ∧ d=b := by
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
  have ent : N*(4*(J*L*K))≤10*B^2 := by
    apply le_of_mul_le_mul_left _ r
    unfold N
    nlinarith only [small,mul_le_mul_of_nonneg_right big d2]
  have cap : N ≤ 10*B^2 := by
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
  exact nearTight r nn bp range p0 s0 ss
    (by nlinarith only [corr,sq_nonneg B]) sum (le_max_left _ _) (le_max_right _ _) rfl rfl
    cap (by linarith only [d2]) ent (le_trans v.u2 (by linarith only [jt]))
    (le_trans v.u4 (by linarith only [kt])) (le_trans h3 (by linarith only [lt]))

#print axioms forceTight
#print axioms nearTight
#print axioms actualTight
#check actualTight
end Cyclic88
