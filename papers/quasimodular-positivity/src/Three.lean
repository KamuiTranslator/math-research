-- KAMUI Decision AI / Kamui Translator · 002 · exact divisor convolutions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import QuasiModularForms.Eisenstein
open Finset PowerSeries ArithmeticFunction QExpansion
open scoped sigma
noncomputable section
namespace KamuiLattice
set_option maxHeartbeats 1800000
abbrev Point := (ℕ × ℕ) × (ℕ × ℕ)
def points (n : ℕ) : Finset Point :=
 (antidiagonal n).biUnion fun i => i.1.divisorsAntidiagonal ×ˢ i.2.divisorsAntidiagonal

theorem mem {n x a y b : ℕ} : ((x,a),(y,b)) ∈ points n ↔
    x*a+y*b=n ∧ 0<x ∧ 0<a ∧ 0<y ∧ 0<b := by
  simp only [points, mem_biUnion, mem_antidiagonal, mem_product, Nat.mem_divisorsAntidiagonal]
  constructor
  · rintro ⟨⟨i,j⟩,e,⟨rfl,h⟩,rfl,k⟩
    refine ⟨e,?_⟩
    simp only [ne_eq, Nat.mul_eq_zero, not_or] at h k
    exact ⟨Nat.pos_of_ne_zero h.1,Nat.pos_of_ne_zero h.2,Nat.pos_of_ne_zero k.1,Nat.pos_of_ne_zero k.2⟩
  · rintro ⟨h,hx,ha,hy,hb⟩
    exact ⟨(x*a,y*b),h,⟨rfl,Nat.mul_ne_zero (by omega) (by omega)⟩,rfl,Nat.mul_ne_zero (by omega) (by omega)⟩

def xy (f : ℝ → ℝ → ℝ) (p : Point) := f p.1.1 p.2.1
def conv (n : ℕ) (f : ℝ → ℝ → ℝ) := ∑ p ∈ points n, xy f p

theorem eval_conv (n k l : ℕ) :
    conv n (fun x y => x^k*y^l) = coeff n (qSigma k*qSigma l) := by
  have e (m u : ℕ) : (∑ p ∈ m.divisorsAntidiagonal, (p.1 : ℝ)^u) = (σ u m : ℝ) := by
    rw [Nat.sum_divisorsAntidiagonal (fun d _ => (d : ℝ)^u),sigma_apply]
    push_cast
    rfl
  unfold conv points
  rw [PowerSeries.coeff_mul, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl ?_
    intro i _
    rw [Finset.sum_product]
    simp only [xy,← Finset.mul_sum,← Finset.sum_mul,e,qSigma,coeff_mk]
  · intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro p hp1 hp2
    simp only [mem_product,Nat.mem_divisorsAntidiagonal] at hp1 hp2
    exact hij (Prod.ext (hp1.1.1.symm.trans hp2.1.1) (hp1.2.1.symm.trans hp2.2.1))

def turn (p : Point) : Point :=
  let ((x,a),(y,b)) := p
  if x<y then ((x,a+b),(y-x,b)) else ((x-y,a),(y,a+b))

def back (p : Point) : Point :=
  let ((x,a),(y,b)) := p
  if b<a then ((x,a-b),(x+y,b)) else ((x+y,a),(y,b-a))

theorem off (n : ℕ) (F R : ℝ → ℝ → ℝ)
    (hl : ∀ x y, F x (x+y)=R x y) (hr : ∀ x y, F (x+y) y=R x y) :
    (∑ p ∈ points n with ¬p.1.1=p.2.1, xy F p) =
    ∑ p ∈ points n with ¬p.1.2=p.2.2, xy R p := by
  refine sum_bij' (fun p _ => turn p) (fun p _ => back p) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨x,a⟩,y,b⟩ h
    simp only [mem_filter, mem] at h
    simp only [turn]; split
    · simp only [mem_filter,mem,Nat.mul_add,Nat.sub_mul]
      have := Nat.mul_le_mul_right b (show x≤y by omega)
      omega
    · simp only [mem_filter,mem,Nat.mul_add,Nat.sub_mul]
      have := Nat.mul_le_mul_right a (show y≤x by omega)
      omega
  · rintro ⟨⟨x,a⟩,y,b⟩ h
    simp only [mem_filter, mem] at h
    simp only [back]; split
    · simp only [mem_filter,mem,Nat.add_mul,Nat.mul_sub]
      have := Nat.mul_le_mul_left x (show b≤a by omega)
      omega
    · simp only [mem_filter,mem,Nat.add_mul,Nat.mul_sub]
      have := Nat.mul_le_mul_left y (show a≤b by omega)
      omega
  · rintro ⟨⟨x,a⟩,y,b⟩ h
    simp only [mem_filter,mem] at h
    by_cases hxy : x<y
    · simp [turn,hxy,back,show b<a+b by omega,Nat.add_sub_of_le hxy.le]
    · simp [turn,hxy,back,show ¬a+b<a by omega,Nat.sub_add_cancel (show y≤x by omega)]
  · rintro ⟨⟨x,a⟩,y,b⟩ h
    simp only [mem_filter,mem] at h
    by_cases hab : b<a
    · simp [back,hab,turn,show x<x+y by omega,Nat.sub_add_cancel hab.le]
    · simp [back,hab,turn,show ¬x+y<y by omega,Nat.add_sub_of_le (show a≤b by omega)]
  · rintro ⟨⟨x,a⟩,y,b⟩ h
    simp only [mem_filter,mem] at h
    simp only [turn];split
    · simp only [xy,←hl,←Nat.cast_add,Nat.add_sub_of_le (show x≤y by omega)]
    · simp only [xy,←hr,←Nat.cast_add,Nat.sub_add_cancel (show y≤x by omega)]
abbrev Index := Σ _ : ℕ × ℕ, ℕ
def diagPoints (n : ℕ) := n.divisorsAntidiagonal.sigma (fun p => range (p.2-1))
def pack (p : Point) : Index := ⟨(p.1.1,p.1.2+p.2.2),p.1.2-1⟩
def unpack (i : Index) : Point := ((i.1.1,i.2+1),(i.1.1,i.1.2-(i.2+1)))
def rot (p : Point) : Point := (p.1.swap,p.2.swap)

theorem sumDiag (n : ℕ) (g : Point → ℝ) :
    (∑ p ∈ points n with p.1.1=p.2.1, g p) =
    ∑ d ∈ n.divisorsAntidiagonal, ∑ i ∈ range (d.2-1), g ((d.1,i+1),(d.1,d.2-(i+1))) := by
  trans ∑ i ∈ diagPoints n, g (unpack i)
  · refine sum_bij' (fun p _ => pack p) (fun i _ => unpack i) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨⟨x,a⟩,y,b⟩ hp
      simp only [mem_filter,mem] at hp
      obtain ⟨⟨hn,hx,ha,_,hb⟩,rfl⟩ := hp
      simp only [pack,diagPoints,mem_sigma,Nat.mem_divisorsAntidiagonal,mem_range]
      rw [Nat.mul_add]
      have hxa := Nat.mul_pos hx ha
      exact ⟨⟨hn,by omega⟩,by omega⟩
    · rintro ⟨⟨d,e⟩,i⟩ hi
      simp only [diagPoints,mem_sigma,Nat.mem_divisorsAntidiagonal,mem_range] at hi
      have hd : 0 < d := Nat.pos_of_ne_zero fun he => by simp [he] at hi;omega
      simp only [unpack,mem_filter,mem]
      rw [← Nat.mul_add,Nat.add_sub_of_le (show i+1≤e by omega)]
      exact ⟨⟨hi.1.1,hd,by omega,hd,by omega⟩,trivial⟩
    · rintro ⟨⟨x,a⟩,y,b⟩ hp
      simp only [mem_filter,mem] at hp
      obtain ⟨⟨_,_,ha,_,_⟩,rfl⟩ := hp
      simp [pack,unpack,Nat.sub_add_cancel ha]
    · rintro ⟨⟨d,e⟩,i⟩ hi
      simp only [diagPoints,mem_sigma,mem_range] at hi
      simp only [pack,unpack,Nat.add_sub_cancel,Nat.add_sub_of_le (show i+1≤e by omega)]
    · rintro ⟨⟨x,a⟩,y,b⟩ hp
      simp only [mem_filter,mem] at hp
      congr 1
      obtain ⟨⟨_,_,ha,_,_⟩,rfl⟩ := hp
      simp [pack,unpack,Nat.sub_add_cancel ha]
  · exact Finset.sum_sigma _ (fun p => range (p.2-1)) (fun i : Index => g (unpack i))

theorem swapDiag (n : ℕ) (g : Point → ℝ) :
    (∑ p ∈ points n with p.1.2=p.2.2, g p) =
    ∑ d ∈ n.divisorsAntidiagonal, ∑ i ∈ range (d.2-1), g ((i+1,d.1),(d.2-(i+1),d.1)) := by
  trans ∑ p ∈ points n with p.1.1=p.2.1, g (rot p)
  · refine sum_bij' (fun p _ => rot p) (fun p _ => rot p) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    all_goals
      rintro ⟨⟨x,a⟩,y,b⟩ hp
      simp only [rot, Prod.swap, mem_filter,mem] at *
      rw [Nat.mul_comm a x,Nat.mul_comm b y];omega
  · exact sumDiag n (fun p => g (rot p))
theorem total_rel (n : ℕ) (F R J : ℝ → ℝ → ℝ)
    (hl : ∀ x y, F x (x+y)=R x y) (hr : ∀ x y, F (x+y) y=R x y)
    (hj0 : ∀ d, J d 0 = 0)
    (hj : ∀ d t, J d (t+1)=J d t + R (t+1) (d-(t+1))) :
    conv n F - conv n R =
    ∑ d ∈ n.divisors, ((((n/d:ℕ):ℝ)-1)*F d d - J d ((d:ℝ)-1)) := by
  have h := off n F R hl hr
  unfold conv
  rw [← sum_filter_add_sum_filter_not _ (fun p => p.1.1=p.2.1) (xy F),
    ← sum_filter_add_sum_filter_not _ (fun p => p.1.2=p.2.2) (xy R),
    h,add_sub_add_right_eq_sub,sumDiag,swapDiag]
  let T (d : ℕ) := ∑ i ∈ range (d-1), R ↑(i+1) ↑(d-(i+1))
  have ht (d : ℕ) (hd : 0<d) : T d=J d ((d:ℝ)-1) := by
    have tel (k : ℕ) (hk : k<d) :
        (∑ i ∈ range k, R ↑(i+1) ↑(d-(i+1))) = J d k := by
      induction k with
      | zero => simp [hj0]
      | succ k ih =>
        rw [sum_range_succ,ih (by omega),Nat.cast_sub (by omega),Nat.cast_succ,hj]
    unfold T
    rw [tel _ (by omega), Nat.cast_sub hd,Nat.cast_one]
  simp only [xy, sum_const,card_range,nsmul_eq_mul]
  rw [Nat.sum_divisorsAntidiagonal (fun d e => ((e-1:ℕ):ℝ)*F d d),
      Nat.sum_divisorsAntidiagonal (fun _ e => T e),Nat.sum_div_divisors n T,←sum_sub_distrib]
  apply sum_congr rfl
  intro d hd
  have h1 := Nat.pos_of_mem_divisors hd
  have h2 := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2)
    (Nat.mem_divisors.mp hd).1) h1
  rw [← ht d h1,Nat.cast_sub h2,Nat.cast_one]

theorem conv_sym (n k l : ℕ) : conv n (fun x y => x^k*y^l) =
    conv n (fun x y => x^l*y^k) := by
  rw [eval_conv,eval_conv,mul_comm]

theorem conv_sigma (n k : ℕ) :
    (∑ d ∈ n.divisors, (d:ℝ)^k) = (σ k n : ℝ) := by
  rw [sigma_apply]; push_cast; rfl

theorem div_mul (n d : ℕ) (hd : d ∈ n.divisors) : ((n/d:ℕ):ℝ)*d = n := by
  exact_mod_cast Nat.div_mul_cancel (Nat.mem_divisors.mp hd).1

end KamuiLattice
end

open Finset PowerSeries ArithmeticFunction QExpansion
open scoped sigma
noncomputable section
namespace KamuiLattice
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false

set_option linter.unnecessarySeqFocus false

theorem conv_sub (n : ℕ) (F G : ℝ → ℝ → ℝ) :
    conv n (fun x y => F x y-G x y) = conv n F-conv n G := by
  unfold conv xy;rw [sum_sub_distrib]
theorem conv_add (n : ℕ) (F G : ℝ → ℝ → ℝ) :
    conv n (fun x y => F x y+G x y) = conv n F+conv n G := by
  unfold conv xy;rw [sum_add_distrib]
theorem conv_mul (n : ℕ) (a : ℝ) (F : ℝ → ℝ → ℝ) :
    conv n (fun x y => a*F x y) = a*conv n F := by
  unfold conv xy;rw [mul_sum]

def F2 (x y : ℝ) := -6*(x^2-x*y+y^2)
def R2 (x y : ℝ) := F2 x (x+y)
def J2 (d x : ℝ) := -6*d^2*x + 3*d*x^2 + 3*d*x - 2*x^3 - 3*x^2 - x
def P2 (n d : ℝ) := 5*d^3 + (1-6*n)*d^1

theorem e2 (n : ℕ) : 12*coeff n (qSigma 1*qSigma 1) = 5*(σ 3 n : ℝ) + (1-6*n)*(σ 1 n : ℝ) := by
  have eq := total_rel n F2 R2 J2 (fun _ _ => rfl)
    (by intro x y; unfold R2 F2;ring)
    (by intro d;unfold J2;ring)
    (by intro d x;unfold J2 R2 F2;ring)
  have ev : conv n F2-conv n R2 = 12*coeff n (qSigma 1*qSigma 1) := by
    rw [←conv_sub,show (fun x y => F2 x y-R2 x y) =
                        (fun x y => 12*(x^1*y^1)) from by funext x y;unfold R2 F2;ring]
    rw [conv_mul n 12 (fun x y => x^1*y^1),eval_conv]
  rw [←ev,eq]
  trans ∑ d ∈ n.divisors, P2 n d
  · apply sum_congr rfl
    intro d hd
    have hu (u v : ℝ) : (u-1)*F2 v v - J2 v (v-1)=P2 (u*v) v := by unfold F2 J2 P2;ring
    rw [hu,div_mul n d hd]
  · unfold P2
    simp only [sum_add_distrib,sum_sub_distrib,←Finset.mul_sum,conv_sigma]


def F4 (x y : ℝ) := -30*(x^2-x*y+y^2)^2
def R4 (x y : ℝ) := F4 x (x+y)
def J4 (d x : ℝ) := -30*d^4*x + 30*d^3*x^2 + 30*d^3*x - 30*d^2*x^3 - 45*d^2*x^2 - 15*d^2*x + 15*d*x^4 + 30*d*x^3 + 15*d*x^2 - 6*x^5 - 15*x^4 - 10*x^3 + x
def P4 (n d : ℝ) := 21*d^5 + (10-30*n)*d^3 - d^1

theorem e4 (n : ℕ) : 240*coeff n (qSigma 1*qSigma 3) = 21*(σ 5 n : ℝ) + (10-30*n)*(σ 3 n : ℝ) - (σ 1 n : ℝ) := by
  have eq := total_rel n F4 R4 J4 (fun _ _ => rfl)
    (by intro x y; unfold R4 F4;ring)
    (by intro d;unfold J4;ring)
    (by intro d x;unfold J4 R4 F4;ring)
  have ev : conv n F4-conv n R4 = 240*coeff n (qSigma 1*qSigma 3) := by
    rw [←conv_sub,show (fun x y => F4 x y-R4 x y) =
                        (fun x y => 120*(x^1*y^3+x^3*y^1)) from by funext x y;unfold R4 F4;ring]
    rw [conv_mul n 120 (fun x y => x^1*y^3+x^3*y^1),conv_add,conv_sym n 3 1,eval_conv];ring
  rw [←ev,eq]
  trans ∑ d ∈ n.divisors, P4 n d
  · apply sum_congr rfl
    intro d hd
    have hu (u v : ℝ) : (u-1)*F4 v v - J4 v (v-1)=P4 (u*v) v := by unfold F4 J4 P4;ring
    rw [hu,div_mul n d hd]
  · unfold P4
    simp only [sum_add_distrib,sum_sub_distrib,←Finset.mul_sum,conv_sigma]


def F6 (x y : ℝ) := -42*(x^2-x*y+y^2)^3+747*x^2*y^2*(x-y)^2
def R6 (x y : ℝ) := F6 x (x+y)
def J6 (d x : ℝ) := -42*d^6*x + 63*d^5*x^2 + 63*d^5*x + 165*d^4*x^3 + 495*d^4*x^2/2 + 165*d^4*x/2 - 300*d^3*x^4 - 600*d^3*x^3 - 300*d^3*x^2 + 99*d^2*x^5 + 495*d^2*x^4/2 + 165*d^2*x^3 - 33*d^2*x/2 + 21*d*x^6 + 63*d*x^5 + 105*d*x^4/2 - 21*d*x^2/2 - 6*x^7 - 21*x^6 - 21*x^5 + 7*x^3 - x
def P6 (n d : ℝ) := (21-42*n)*d^5 + 20*d^3 + d^1

theorem e6 (n : ℕ) : 504*coeff n (qSigma 1*qSigma 5) - 2400*coeff n (qSigma 3*qSigma 3) = (21-42*n)*(σ 5 n : ℝ) + 20*(σ 3 n : ℝ) + (σ 1 n : ℝ) := by
  have eq := total_rel n F6 R6 J6 (fun _ _ => rfl)
    (by intro x y; unfold R6 F6;ring)
    (by intro d;unfold J6;ring)
    (by intro d x;unfold J6 R6 F6;ring)
  have ev : conv n F6-conv n R6 = 504*coeff n (qSigma 1*qSigma 5) - 2400*coeff n (qSigma 3*qSigma 3) := by
    rw [←conv_sub,show (fun x y => F6 x y-R6 x y) =
                        (fun x y => 252*(x^1*y^5+x^5*y^1)-2400*(x^3*y^3)) from by funext x y;unfold R6 F6;ring]
    rw [conv_sub,conv_mul n 252 (fun x y => x^1*y^5+x^5*y^1),conv_mul n 2400 (fun x y => x^3*y^3),conv_add,conv_sym n 5 1,eval_conv,eval_conv];ring
  rw [←ev,eq]
  trans ∑ d ∈ n.divisors, P6 n d
  · apply sum_congr rfl
    intro d hd
    have hu (u v : ℝ) : (u-1)*F6 v v - J6 v (v-1)=P6 (u*v) v := by unfold F6 J6 P6;ring
    rw [hu,div_mul n d hd]
  · unfold P6
    simp only [sum_add_distrib,sum_sub_distrib,←Finset.mul_sum,conv_sigma]
end KamuiLattice
open KamuiLattice
namespace VerifiedRamanujan

theorem E2 : D E₂ = (1 / 12 : ℝ) • (E₂ * E₂ - E₄) := by
  ext n
  simp only [coeff_D,E₂,E₄,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,
    map_add,map_sub,PowerSeries.coeff_smul,smul_eq_mul,coeff_qSigma]
  have hc : (n:ℝ) * (coeff n (1:ℝ⟦X⟧)) = 0 := by
    rw [←coeff_D,D_one,_root_.map_zero]
  linarith only [hc,e2 n]

theorem E4 : D E₄ = (1 / 3 : ℝ) • (E₂ * E₄ - E₆) := by
  ext n
  simp only [coeff_D,E₂,E₄,E₆,sub_mul,mul_sub,mul_add,smul_mul_assoc,mul_smul_comm,
    one_mul,mul_one,map_add,map_sub,PowerSeries.coeff_smul,smul_eq_mul,coeff_qSigma]
  have hc : (n:ℝ) * (coeff n (1:ℝ⟦X⟧)) = 0 := by
    rw [←coeff_D,D_one,_root_.map_zero]
  linarith only [hc,e4 n]

theorem E6 : D E₆ = (1 / 2 : ℝ) • (E₂ * E₆ - E₄ * E₄) := by
  ext n
  simp only [coeff_D,E₂,E₄,E₆,sub_mul,mul_sub,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,
    one_mul,mul_one,map_add,map_sub,PowerSeries.coeff_smul,smul_eq_mul,coeff_qSigma]
  have hc : (n:ℝ) * (coeff n (1:ℝ⟦X⟧)) = 0 := by
    rw [←coeff_D,D_one,_root_.map_zero]
  linarith only [hc,e6 n]

#print axioms VerifiedRamanujan.E2
#print axioms VerifiedRamanujan.E4
#print axioms VerifiedRamanujan.E6
end VerifiedRamanujan
