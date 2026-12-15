

import Integrated

section


open PowerSeries Finset QExpansion KanekoZagier ArithmeticFunction
open scoped sigma
namespace KK
noncomputable section
set_option maxHeartbeats 3000000

def γ (w : ℝ) := -(w*(w+2))/48
def c (w : ℝ) := 3*(w+4)^2/(16*(w+1)*(w+2)^2*(w+3))
def step (w : ℝ) (f : ℝ⟦X⟧) := c w • (-L₂ (w-2) (γ w) f)

theorem step_eq (w : ℝ) (f : ℝ⟦X⟧) :
    step w f = c w • ((w*(w+1)/36) • (E₄*f) - serreDIter (w-2) 2 f) := by
  rw [step, L₂_eq_L₂S, L₂S, γ]
  module

/-- Auxiliary seed at weight zero. Only N ≥ 1 is used in the conjecture. -/
def X4 : ℕ → ℝ⟦X⟧
 | 0 => 1
 | N+1 => step (4*(N:ℝ)) (X4 N)

def X42 (N : ℕ) : ℝ⟦X⟧ := (6/(4*(N:ℝ)+1)) • serreD (4*(N:ℝ)-2) (X4 N)

theorem seed : X4 1 = (1/288:ℝ) • (E₄-E₂*E₂) := by
  rw [X4, X4, step, L₂, γ, c, VerifiedRamanujan.E2]
  simp only [Nat.cast_zero, D_one, D_zero, mul_zero, mul_one, smul_zero, sub_zero,
    zero_mul, zero_add]
  module

theorem ode_step {w : ℝ} {f : ℝ⟦X⟧} (h : L₃ (w-2) 0 0 f = 0) :
    L₃ (w+4-2) 0 0 (step w f) = 0 := by
  rw [show w+4-2 = w-2+4 by ring, step, smul_neg, ← neg_smul, L₃_smul,
      L₃_comp_L₂_eq_L₂_comp_L₃ (w-2) 0 0 (γ w) 0 0 (γ (w+2)) ?_ ?_ ?_ ?_,
      h, L₂_zero, smul_zero]
  all_goals (simp only [shiftA, shiftB, shiftC, shiftA', shiftB', shiftC', γ]; ring)

theorem ode (N : ℕ) : L₃ (4*(N:ℝ)-2) 0 0 (X4 N) = 0 := by
  induction N with
  | zero =>
    rw [X4, L₃]
    norm_num
  | succ N ih =>
    rw [X4, Nat.cast_succ, show 4*((N:ℝ)+1)-2 = 4*(N:ℝ)+4-2 by ring]
    exact ode_step ih
#print axioms KK.ode
#print axioms KK.seed
#print axioms KK.step_eq
end
end KK

end

section


open PowerSeries Finset QExpansion KanekoZagier ArithmeticFunction
open scoped sigma
namespace KK
noncomputable section
set_option maxHeartbeats 3000000

theorem sigma_gap (m : ℕ) : (m : ℝ) * (σ 1 m : ℝ) ≤ (σ 3 m : ℝ) := by
  have h : ∑ d ∈ m.divisors, (m : ℝ) * ((d : ℝ) + ((m / d : ℕ) : ℝ))
         ≤ ∑ d ∈ m.divisors, ((d : ℝ)^3 + ((m / d : ℕ) : ℝ)^3) := by
    apply Finset.sum_le_sum
    intro d hd
    have hm : (d : ℝ) * ((m / d : ℕ) : ℝ) = m := by
      exact_mod_cast Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
    have hz : 0 ≤ ((d : ℝ) + ((m / d : ℕ) : ℝ)) * ((d : ℝ) - ((m / d : ℕ) : ℝ))^2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    calc
      _ = (d : ℝ) * ((m / d : ℕ) : ℝ) * (d + ((m / d : ℕ) : ℝ)) := by rw [hm]
      _ ≤ _ := by nlinarith only [hz]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Nat.sum_div_divisors m (fun d => (d : ℝ)),
      Nat.sum_div_divisors m (fun d => (d : ℝ)^3)] at h
  rw [sigma_apply, sigma_apply]
  push_cast
  simp only [pow_one]
  linarith

def pref (w n : ℝ) := 12*n+w+2
def den (n : ℝ) := 12*n^2
def kernel (w : ℝ) (n j : ℕ) := pref w n * K₃ (w-2) 0 0 n j - den n * K₂ (w-2) (γ w) n j

def P (w j r : ℝ) :=
  (w+2) * (24*j^3 + 6*j^2*(w+2*(w+6)*r)
  + 6*j*r*((w+3)*(w+4) + 2*(w^2+3*w+6)*(r-1))
  + r^2*((w+2)*(w+3)*(w+4) + 12*(w^2+2*w+2)*(r-1)))

theorem kernel_pos {w : ℝ} (hw : 0 ≤ w) {n j : ℕ} (hj : j < n) :
    0 < kernel w n j := by
  let r : ℝ := ((n-j : ℕ) : ℝ)
  have hr : 1 ≤ r := by dsimp [r]; exact_mod_cast (show 1 ≤ n-j by omega)
  have hr0 : 0 < r := by linarith
  have hr1 : 0 ≤ r-1 := by linarith
  have hrj : r = (n : ℝ)-j := Nat.cast_sub hj.le
  have hk : kernel w n j = P w j r * (σ 1 (n-j) : ℝ) +
       60*(n:ℝ)^2*w*(w+2) * ((σ 3 (n-j) : ℝ) - r * (σ 1 (n-j) : ℝ)) := by
    rw [kernel, K₃, K₂, hrj]
    unfold P pref den γ
    ring
  rw [hk]
  have hP : 0 < P w j r := by unfold P; positivity
  exact add_pos_of_pos_of_nonneg (mul_pos hP (_root_.sigma_pos (by omega)))
    (mul_nonneg (by positivity) (sub_nonneg.mpr (sigma_gap (n-j))))

theorem elim (w : ℝ) (f : ℝ⟦X⟧) (n : ℕ) (hode : L₃ (w-2) 0 0 f = 0) :
    den n * coeff n (step w f) =
    c w * ∑ j ∈ range n, kernel w n j * coeff j f := by
  have hlin : κ₃ (w-2) 0 0 n * coeff n f +
      ∑ j ∈ range n, K₃ (w-2) 0 0 n j * coeff j f = 0 := by
    rw [← coeff_L₃, hode, _root_.map_zero]
  have he : pref w n * κ₃ (w-2) 0 0 n = den n * κ₂ (w-2) (γ w) n := by
    rw [κ₃, κ₂, pref, den, γ]
    ring
  have hsum : (∑ j ∈ range n, kernel w n j * coeff j f) =
      pref w n * (∑ j ∈ range n, K₃ (w-2) 0 0 n j * coeff j f) -
      den n * (∑ j ∈ range n, K₂ (w-2) (γ w) n j * coeff j f) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by unfold kernel; ring
  rw [step, PowerSeries.coeff_smul, smul_eq_mul, map_neg, coeff_L₂, hsum,
    show (∑ j ∈ range n, K₃ (w-2) 0 0 n j * coeff j f) =
      -(κ₃ (w-2) 0 0 n * coeff n f) by linarith only [hlin],
    show pref w n * -(κ₃ (w-2) 0 0 n * coeff n f) =
       -(den n * κ₂ (w-2) (γ w) n * coeff n f) by rw [mul_neg, ← mul_assoc, he]]
  ring

theorem kernel_edge (N : ℕ) :
    c (4*(N:ℝ)) * kernel (4*(N:ℝ)) (N+1) N = den (↑(N+1:ℕ)) := by
  rw [kernel, K₃, K₂, Nat.add_sub_cancel_left]
  simp only [sigma_apply, Nat.divisors_one, sum_singleton, one_pow, Nat.cast_one, Nat.cast_succ]
  unfold γ c den pref
  field_simp
  ring

#print axioms KK.kernel_pos
#print axioms KK.elim
#print axioms KK.kernel_edge
end
end KK

end

section


open PowerSeries Finset QExpansion KanekoZagier ArithmeticFunction
open scoped sigma
namespace KK
noncomputable section
set_option maxHeartbeats 3000000

def Normal (N : ℕ) (f : ℝ⟦X⟧) := (∀ n, n<N → coeff n f=0) ∧ coeff N f=1

theorem X4_normal (N : ℕ) : Normal N (X4 N) := by
  induction N with
  | zero =>
    exact ⟨fun n h => by omega, by rw [X4,PowerSeries.coeff_one,ite_eq_left rfl]⟩
  | succ N ih =>
    constructor
    · intro n hn
      rw [X4,step,PowerSeries.coeff_smul, smul_eq_mul,map_neg,coeff_L₂]
      have hs : (∑ j ∈ range n, K₂ (4*(N:ℝ)-2) (γ (4*(N:ℝ))) n j * coeff j (X4 N)) = 0 := by
        apply sum_eq_zero
        intro j hj
        rw [ih.1 j (by rw [mem_range] at hj; omega),mul_zero]
      rw [hs,add_zero]
      by_cases h : n=N
      · subst n
        rw [show κ₂ (4*(N:ℝ)-2) (γ (4*(N:ℝ))) N=0 by unfold κ₂ γ;ring]
        ring
      · rw [ih.1 n (by omega)];ring
    · have hd : 0 < den (↑(N+1:ℕ)) := by unfold den; positivity
      apply mul_left_cancel₀ hd.ne'
      rw [X4,elim _ _ _ (ode N), sum_eq_single N, ih.2, mul_one, mul_one, kernel_edge]
      · intro j hj hj'
        rw [ih.1 j (by rw [mem_range] at hj;omega),mul_zero]
      · simp

theorem X4_sign (N : ℕ) :
    (∀ n, 0 ≤ coeff n (X4 N)) ∧ (0<N → ∀ n, N≤n → 0 < coeff n (X4 N)) := by
  induction N with
  | zero =>
    exact ⟨fun n => by rw [X4, PowerSeries.coeff_one];split <;> norm_num, by omega⟩
  | succ N ih =>
    have strict (n : ℕ) (hn : N+1 ≤ n) : 0 < coeff n (X4 (N+1)) := by
      have hn0 : 0 < n := by omega
      have hd : 0 < den n := by unfold den; positivity
      apply pos_of_mul_pos_right _ hd.le
      rw [X4, elim _ _ _ (ode N)]
      refine mul_pos (by unfold c;positivity) (sum_pos' ?_ ?_)
      · intro j hj
        exact mul_nonneg (kernel_pos (by positivity) (mem_range.mp hj)).le (ih.1 j)
      · refine ⟨N,mem_range.mpr hn,?_⟩
        rw [(X4_normal N).2, mul_one]
        exact kernel_pos (by positivity) hn
    refine ⟨?_,fun _ => strict⟩
    intro n
    by_cases hn : N+1 ≤ n
    · exact (strict n hn).le
    · rw [(X4_normal (N+1)).1 n (by omega)]

theorem coeff_X42 (N n : ℕ) :
    coeff n (X42 N) =
    (6/(4*(N:ℝ)+1))*(((n:ℝ)-(4*(N:ℝ)-2)/12)*coeff n (X4 N) +
    2*(4*(N:ℝ)-2)* ∑ j ∈ range n, (σ 1 (n-j) : ℝ)*coeff j (X4 N)) := by
  rw [X42, PowerSeries.coeff_smul,smul_eq_mul,serreD,map_sub,coeff_D,
      PowerSeries.coeff_smul,smul_eq_mul,coeff_E₂_mul]
  ring

theorem X42_normal (N : ℕ) : Normal N (X42 N) := by
  have hs (n : ℕ) (hn : n≤N) :
      (∑ j ∈ range n, (σ 1 (n-j) : ℝ)*coeff j (X4 N)) = 0 := by
    apply sum_eq_zero
    intro j hj
    rw [(X4_normal N).1 j (lt_of_lt_of_le (mem_range.mp hj) hn), mul_zero]
  constructor
  · intro n hn
    rw [coeff_X42, hs n hn.le, (X4_normal N).1 n hn]
    ring
  · rw [coeff_X42,hs N le_rfl,(X4_normal N).2]
    field_simp
    ring

theorem X42_sign {N n : ℕ} (hN : 1≤N) (hn : N≤n) : 0 < coeff n (X42 N) := by
  have hNR : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hnR : (N:ℝ) ≤ n := by exact_mod_cast hn
  rw [coeff_X42]
  refine mul_pos (by positivity) (add_pos_of_pos_of_nonneg
    (mul_pos (by linarith) ((X4_sign N).2 hN n hn)) (mul_nonneg (by linarith) ?_))
  exact sum_nonneg fun j _ => mul_nonneg (by positivity) ((X4_sign N).1 j)

#print axioms KK.X4_normal
#print axioms KK.X4_sign
#print axioms KK.X42_normal
#print axioms KK.X42_sign
end
end KK

end

section


open PowerSeries Finset QExpansion KanekoZagier ArithmeticFunction
namespace KK
noncomputable section
set_option maxHeartbeats 3000000
/-- Real linear combinations of monomials E₂^i E₄^a E₆^b, i ≤ 2, i+2a+3b=m. -/
inductive Q : ℕ → ℝ⟦X⟧ → Prop where
  | zero (m : ℕ) : Q m 0
  | one : Q 0 1
  | e : Q 1 E₂
  | ee : Q 2 (E₂*E₂)
  | add {m f g} : Q m f → Q m g → Q m (f+g)
  | scale {m f} (a : ℝ) : Q m f → Q m (a • f)
  | four {m f} : Q m f → Q (m+2) (E₄*f)
  | six {m f} : Q m f → Q (m+3) (E₆*f)

theorem Q.sub {m f g} (hf : Q m f) (hg : Q m g) : Q m (f-g) := by
  simpa [sub_eq_add_neg] using hf.add (hg.scale (-1))

theorem Q.deriv {m f} (hf : Q m f) : Q (m+1) (serreD (2*(m:ℝ)-2) f) := by
  induction hf with
  | zero => simp only [serreD, D_zero, mul_zero, smul_zero, sub_zero]; exact .zero _
  | one =>
    rw [serreD, D_one, mul_one, zero_sub, ← neg_smul]
    exact .scale _ .e
  | e =>
    rw [serreD, VerifiedRamanujan.E2, Nat.cast_one, mul_one, sub_self, zero_div, zero_smul, sub_zero]
    exact .scale _ (Q.ee.sub (by simpa only [mul_one] using Q.one.four))
  | ee =>
    have hh : serreD (2*↑(2:ℕ)-2) (E₂*E₂) = (-1/6:ℝ) • (E₄*E₂) := by
      rw [serreD, D_mul, VerifiedRamanujan.E2]
      push_cast
      simp only [smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, mul_comm E₂ E₄,
                 mul_assoc]
      module
    rw [hh]
    exact .scale _ Q.e.four
  | add _ _ ih ig => rw [serreD_add]; exact ih.add ig
  | scale a _ ih => rw [serreD_smul]; exact ih.scale a
  | @four m f h ih =>
    rw [serreD_E₄_mul _ (2*(m:ℝ)-2) (by push_cast;ring)]
    exact (h.six.scale _).add ih.four
  | @six m f h ih =>
    rw [serreD_E₆_mul _ (2*(m:ℝ)-2) (by push_cast;ring), mul_assoc E₄ E₄ f]
    exact (h.four.four.scale _).add ih.six

theorem Q_X4 (N : ℕ) : Q (2*N) (X4 N) := by
  induction N with
  | zero => rw [X4, mul_zero]; exact .one
  | succ N ih =>
    rw [X4, step_eq, serreDIter_two, Nat.mul_succ]
    have h := ih.deriv.deriv
    rw [show 2*↑(2*N+1:ℕ)-2 = 4*(N:ℝ)-2+2 by push_cast;ring,
        show 2*↑(2*N:ℕ)-2 = 4*(N:ℝ)-2 by push_cast;ring] at h
    exact .scale _ ((ih.four.scale _).sub h)

theorem Q_X42 (N : ℕ) : Q (2*N+1) (X42 N) := by
  have h := (Q_X4 N).deriv
  rw [show 2*↑(2*N:ℕ)-2 = 4*(N:ℝ)-2 by push_cast;ring] at h
  exact .scale _ h

/-- The only possible monomial without E₄ is E₂^(m % 3) E₆^(m / 3). -/
def top : ℕ → ℝ⟦X⟧
  | 0 => 1
  | 1 => E₂
  | 2 => E₂*E₂
  | m+3 => E₆ * top m

theorem split {m f} (hf : Q m f) :
    ∃ (a : ℝ) (g : ℝ⟦X⟧), Q (m-2) g ∧ (m<2 → g=0) ∧ f = a • top m + E₄*g := by
  induction hf with
  | zero => exact ⟨0,0,.zero _,fun _ => rfl, by simp⟩
  | one => exact ⟨1,0,.zero _,fun _ => rfl, by simp [top]⟩
  | e => exact ⟨1,0,.zero _,fun _ => rfl, by simp [top]⟩
  | ee => exact ⟨1,0,.zero _,fun _ => rfl, by simp [top]⟩
  | add _ _ ih ig =>
    obtain ⟨a,f,hf,h0,ef⟩ := ih
    obtain ⟨b,g,hg,h1,eg⟩ := ig
    exact ⟨a+b,f+g,hf.add hg,fun h => by rw [h0 h,h1 h,add_zero],
       by rw [ef,eg,add_smul,mul_add];abel⟩
  | scale u _ ih =>
    obtain ⟨a,f,hf,h0,ef⟩ := ih
    exact ⟨u*a,u • f,hf.scale u,fun h => by rw [h0 h,smul_zero],
      by rw [ef,smul_add,smul_smul,mul_smul_comm]⟩
  | @four m f h _ => exact ⟨0,f,h,by omega,by simp⟩
  | @six m f _ ih =>
    obtain ⟨a,g,hg,h0,eg⟩ := ih
    refine ⟨a,E₆*g,?_,by omega,?_⟩
    · by_cases hm : m<2
      · rw [h0 hm, mul_zero]; exact .zero _
      · rw [show m+3-2=m-2+3 by omega]; exact hg.six
    · rw [eg,top,mul_add,mul_smul_comm,mul_left_comm E₆ E₄]
#print axioms KK.Q_X4
#print axioms KK.Q_X42
#print axioms KK.split
end
end KK

end

section



open PowerSeries Finset QExpansion
namespace KK
noncomputable section
set_option maxHeartbeats 3000000

/-- Auxiliary canonical series at every half-weight, including 0, 1 and 3. -/
def canonical (m : ℕ) : ℝ⟦X⟧ := if m%2=0 then X4 (m/2) else X42 (m/2)

theorem canonical_Q (m : ℕ) : Q m (canonical m) := by
  unfold canonical
  split
  · have h := Q_X4 (m/2)
    rwa [show 2*(m/2)=m by omega] at h
  · have h := Q_X42 (m/2)
    rwa [show 2*(m/2)+1=m by omega] at h

theorem canonical_normal (m : ℕ) : Normal (m/2) (canonical m) := by
  unfold canonical
  split
  · exact X4_normal _
  · exact X42_normal _

theorem canonical_pos {m n : ℕ} (hm : 2≤m) (hn : m/2≤n) :
    0 < coeff n (canonical m) := by
  unfold canonical
  split
  · exact (X4_sign (m/2)).2 (by omega) n hn
  · exact X42_sign (by omega) hn

theorem div_four_coeff {N : ℕ} {g : ℝ⟦X⟧} (h : ∀ n, n<N → coeff n (E₄*g)=0) :
    ∀ n, n<N → coeff n g=0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have he := h n hn
    rw [coeff_E₄_mul, sum_eq_zero, mul_zero, add_zero] at he
    · exact he
    · intro j hj
      have hj' := mem_range.mp hj
      rw [ih j hj' (lt_trans hj' hn), mul_zero]

/-- The first m/2+1 coefficients determine any series of half-weight m and depth ≤2. -/
theorem determined {m f} (hf : Q m f) (hz : ∀ n, n≤m/2 → coeff n f=0) : f=0 := by
  induction m using Nat.strong_induction_on generalizing f with
  | h m ih =>
    have lower (g : ℝ⟦X⟧) (hg : Q (m-2) g) (hg0 : m<2 → g=0)
        (hs : ∀ n, n<m/2 → coeff n (E₄*g)=0) : g=0 := by
      by_cases hm : m<2
      · exact hg0 hm
      · exact ih (m-2) (by omega) hg (fun n hn => div_four_coeff hs n (by omega))
    obtain ⟨a,g,hg,hg0,ef⟩ := split hf
    obtain ⟨b,t,ht,ht0,et⟩ := split (canonical_Q m)
    have e : b • f - a • canonical m = E₄ * (b • g - a • t) := by
      rw [ef,et,smul_add,smul_add,smul_smul,smul_smul,mul_comm b a,
          mul_sub,mul_smul_comm,mul_smul_comm]
      abel
    have hzero : b • g - a • t=0 := by
      apply lower _ ((hg.scale b).sub (ht.scale a))
      · intro h
        rw [hg0 h,ht0 h,smul_zero,smul_zero,sub_zero]
      · intro n hn
        rw [←e,map_sub,PowerSeries.coeff_smul,PowerSeries.coeff_smul,
          hz n hn.le,(canonical_normal m).1 n hn,smul_zero,smul_zero,sub_zero]
    rw [hzero,mul_zero] at e
    have hl := congrArg (coeff (m/2)) e
    rw [map_sub,PowerSeries.coeff_smul,PowerSeries.coeff_smul,
        hz _ le_rfl,(canonical_normal m).2,smul_zero,smul_eq_mul,mul_one,_root_.map_zero] at hl
    have ha : a=0 := by linarith
    rw [ha,zero_smul,zero_add] at ef
    have hgz : g=0 := lower g hg hg0 (fun n hn => by rw [←ef];exact hz n hn.le)
    rw [ef,hgz,mul_zero]

theorem unique {m f} (hf : Q m f) (h : Normal (m/2) f) : f=canonical m := by
  apply sub_eq_zero.mp
  apply determined (hf.sub (canonical_Q m))
  intro n hn
  rw [map_sub]
  rcases hn.eq_or_lt with e|e
  · rw [e,h.2,(canonical_normal m).2,sub_self]
  · rw [h.1 _ e,(canonical_normal m).1 _ e,sub_self]

/-- All admissible even weights, arbitrary normalized extremal series, all n. -/
theorem kaneko_koike_depth_two {w n : ℕ} {f : ℝ⟦X⟧}
    (hw : 4≤w) (he : w%2=0) (_h6 : w≠6)
    (hf : Q (w/2) f) (hnorm : Normal (w/4) f) (hn : w/4≤n) :
    0 < coeff n f := by
  have eq : w/4=w/2/2 := by omega
  rw [eq] at hnorm hn
  rw [unique hf hnorm]
  exact canonical_pos (by omega) hn

#print axioms KK.determined
#print axioms KK.unique
#print axioms KK.kaneko_koike_depth_two
end
end KK

end

section


open PowerSeries QExpansion ArithmeticFunction
open scoped sigma
namespace KK
noncomputable section
set_option maxHeartbeats 3000000

theorem weight_six : X42 1 = (1/720:ℝ) • (E₂*E₄-E₆) := by
  rw [X42,seed,serreD_smul,serreD,D_sub,D_mul, VerifiedRamanujan.E2, VerifiedRamanujan.E4]
  push_cast
  simp only [smul_mul_assoc,mul_smul_comm,mul_sub,sub_mul,mul_comm E₄ E₂,
             mul_assoc,smul_sub,smul_smul]
  module

theorem weight_six_coeff (n : ℕ) : coeff n (X42 1) = (n:ℝ) * (σ 3 n : ℝ) := by
  have h : X42 1 = (1/240:ℝ) • D E₄ := by
    rw [weight_six,VerifiedRamanujan.E4]
    module
  rw [h,D_E₄,PowerSeries.coeff_smul,PowerSeries.coeff_smul,coeff_mk,smul_eq_mul,smul_eq_mul]
  ring

theorem no_depth_two_monomial_six (a b : ℕ) : 2*2+4*a+6*b≠6 := by omega
#print axioms KK.weight_six
#print axioms KK.weight_six_coeff
#print axioms KK.no_depth_two_monomial_six
end
end KK

end

section


open PowerSeries Finset QExpansion
namespace KK
noncomputable section
set_option maxHeartbeats 3000000

theorem lift_E₄ {f : ℝ⟦X⟧} {N : ℕ} (h : Normal N f) : Normal N (E₄*f) := by
  have e (n : ℕ) (hn : n≤N) : coeff n (E₄*f) = coeff n f := by
    rw [coeff_E₄_mul, sum_eq_zero, mul_zero, add_zero]
    intro j hj
    rw [h.1 j (lt_of_lt_of_le (mem_range.mp hj) hn),mul_zero]
  exact ⟨fun n hn => (e n hn.le).trans (h.1 n hn),(e N le_rfl).trans h.2⟩

/-- A triangular basis member with order n for every n from 0 to ⌊m/2⌋. -/
theorem pivot (m n : ℕ) (hn : n≤m/2) : ∃ f, Q m f ∧ Normal n f := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : n=m/2
    · subst n
      exact ⟨canonical m,canonical_Q m,canonical_normal m⟩
    · obtain ⟨f,hf,h⟩ := ih (m-2) (by omega) (by omega)
      have h4 := hf.four
      rw [show m-2+2=m by omega] at h4
      exact ⟨_,h4,lift_E₄ h⟩

/-- Interpolate any first k coefficients up to the dimension bound. -/
theorem interpolate (m k : ℕ) (a : ℕ → ℝ) (h : k≤m/2+1) :
    ∃ f, Q m f ∧ ∀ n, n<k → coeff n f=a n := by
  induction k with
  | zero => exact ⟨0,.zero m,fun n hn => by omega⟩
  | succ k ih =>
    obtain ⟨g,hg,e⟩ := ih (by omega)
    obtain ⟨v,hv,hvn⟩ := pivot m k (by omega)
    refine ⟨_,hg.add (hv.scale (a k - coeff k g)),?_⟩
    intro n hn
    rw [map_add,PowerSeries.coeff_smul,smul_eq_mul]
    by_cases he : n=k
    · rw [he,hvn.2];ring
    · rw [e n (by omega),hvn.1 n (by omega),mul_zero,add_zero]

/-- A concrete dimension certificate: the first m/2+1 coefficients are free coordinates. -/
theorem prefix_bijection (m : ℕ) (a : ℕ → ℝ) :
    ∃! f, Q m f ∧ ∀ n, n≤m/2 → coeff n f=a n := by
  obtain ⟨g,hg,e⟩ := interpolate m (m/2+1) a le_rfl
  refine ⟨g,⟨hg,fun n hn => e n (by omega)⟩,?_⟩
  rintro f ⟨hf,h⟩
  apply sub_eq_zero.mp
  apply determined (hf.sub hg)
  intro n hn
  rw [map_sub,h n hn,e n (by omega),sub_self]

/-- A complex-coefficient level-one polynomial is a pair of real polynomials, because
all three generators have real Fourier coefficients. The normalized imaginary prefix vanishes. -/
theorem complex_depth_two {w n : ℕ} {rePart imPart : ℝ⟦X⟧}
    (hw : 4≤w) (he : w%2=0) (h6 : w≠6)
    (hr : Q (w/2) rePart) (hi : Q (w/2) imPart)
    (hnorm : Normal (w/4) rePart)
    (hzero : ∀ j, j≤w/4 → coeff j imPart=0) (hn : w/4≤n) :
    imPart=0 ∧ 0 < coeff n rePart := by
  exact ⟨determined hi (fun j hj => hzero j (by omega)),
    kaneko_koike_depth_two hw he h6 hr hnorm hn⟩
#print axioms KK.prefix_bijection
#print axioms KK.complex_depth_two
end
end KK

end


section


open PowerSeries Finset QExpansion
namespace KK
noncomputable section
set_option maxHeartbeats 3500000

/-- For a representing polynomial P, write P(1+u,1,1)=a*u²+b*u+[q⁰]f. -/
inductive Jet : ℕ → ℝ⟦X⟧ → ℝ → ℝ → Prop where
  | zero (m : ℕ) : Jet m 0 0 0
  | one : Jet 0 1 0 0
  | e : Jet 1 E₂ 0 1
  | ee : Jet 2 (E₂*E₂) 1 2
  | add {m f g a b d e} : Jet m f a b → Jet m g d e → Jet m (f+g) (a+d) (b+e)
  | scale {m f a b} (x : ℝ) : Jet m f a b → Jet m (x • f) (x*a) (x*b)
  | four {m f a b} : Jet m f a b → Jet (m+2) (E₄*f) a b
  | six {m f a b} : Jet m f a b → Jet (m+3) (E₆*f) a b

theorem Jet.Qmem {m f a b} (h : Jet m f a b) : Q m f := by
  induction h with
  | zero => exact .zero _
  | one => exact .one
  | e => exact .e
  | ee => exact .ee
  | add _ _ ih ig => exact ih.add ig
  | scale x _ ih => exact ih.scale x
  | four _ ih => exact ih.four
  | six _ ih => exact ih.six

theorem Jet.sub {m f g a b d e} (hf : Jet m f a b) (hg : Jet m g d e) :
    Jet m (f-g) (a-d) (b-e) := by
  simpa [sub_eq_add_neg] using hf.add (hg.scale (-1))

theorem Jet.adjust {m f a b d e} (h : Jet m f a b) (h1 : a=d) (h2 : b=e) :
    Jet m f d e := by rw [←h1,←h2];exact h

def lam (m : ℕ) := (2-2*(m:ℝ))/12

theorem Jet.deriv {m f a b} (hf : Jet m f a b) :
    Jet (m+1) (serreD (2*(m:ℝ)-2) f) (lam m*a+b/12) (lam m*b+coeff 0 f/6) := by
  induction hf with
  | zero => simp only [serreD, D_zero, mul_zero, smul_zero, sub_zero, _root_.map_zero,
                         zero_div, add_zero];exact .zero _
  | one =>
    rw [serreD, D_one, mul_one, zero_sub, ← neg_smul, PowerSeries.coeff_one, ite_eq_left rfl]
    apply (Jet.e.scale _).adjust <;> push_cast <;> ring
  | e =>
    rw [serreD, VerifiedRamanujan.E2, Nat.cast_one, mul_one, sub_self, zero_div, zero_smul, sub_zero]
    have h4 : Jet 2 E₄ 0 0 := by simpa only [mul_one] using Jet.one.four
    have h2 : coeff 0 E₂=1 := by simpa using coeff_E₂_mul 1 0
    rw [h2]
    apply ((Jet.ee.sub h4).scale _).adjust <;> unfold lam <;> push_cast <;> ring
  | ee =>
    have hh : serreD (2*↑(2:ℕ)-2) (E₂*E₂) = (-1/6:ℝ) • (E₄*E₂) := by
      rw [serreD, D_mul, VerifiedRamanujan.E2]
      push_cast
      simp only [smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, mul_comm E₂ E₄, mul_assoc]
      module
    have h2 : coeff 0 E₂=1 := by simpa using coeff_E₂_mul 1 0
    rw [hh,coeff_E₂_mul,h2,range_zero,sum_empty]
    apply (Jet.e.four.scale _).adjust <;> unfold lam <;> push_cast <;> ring
  | add _ _ ih ig =>
    rw [serreD_add,map_add]
    apply (ih.add ig).adjust <;> ring
  | scale u _ ih =>
    rw [serreD_smul,PowerSeries.coeff_smul,smul_eq_mul]
    apply (ih.scale u).adjust <;> ring
  | @four m f a b h ih =>
    rw [serreD_E₄_mul _ (2*(m:ℝ)-2) (by push_cast;ring),coeff_E₄_mul,range_zero,sum_empty]
    apply ((h.six.scale _).add ih.four).adjust <;> unfold lam <;> push_cast <;> ring
  | @six m f a b h ih =>
    rw [serreD_E₆_mul _ (2*(m:ℝ)-2) (by push_cast;ring), mul_assoc E₄ E₄ f,
        coeff_E₆_mul,range_zero,sum_empty]
    apply ((h.four.four.scale _).add ih.six).adjust <;> unfold lam <;> push_cast <;> ring

theorem exact_X4 (N : ℕ) : ∃ a b, Jet (2*(N+1)) (X4 (N+1)) a b ∧ a<0 ∧ b<0 ∧ 2*a≤b := by
  induction N with
  | zero =>
    have h4 : Jet 2 E₄ 0 0 := by simpa only [mul_one] using Jet.one.four
    rw [Nat.zero_add,seed]
    exact ⟨_,_,(h4.sub Jet.ee).scale _,by norm_num,by norm_num,by norm_num⟩
  | succ N ih =>
    obtain ⟨a,b,h,ha,hb,hab⟩ := ih
    let w : ℝ := 4*↑(N+1:ℕ)
    have hw : 4≤w := by dsimp [w];push_cast;linarith [Nat.cast_nonneg (α:=ℝ) N]
    have hz := (X4_normal (N+1)).1 0 (by omega)
    have hzz : coeff 0 (serreD (2*↑(2*(N+1):ℕ)-2) (X4 (N+1)))=0 := by
      rw [serreD,map_sub,coeff_D, PowerSeries.coeff_smul,smul_eq_mul,coeff_E₂_mul,
          hz,range_zero,sum_empty];ring
    have hd := h.deriv.deriv
    rw [hzz,hz,show 2*↑(2*(N+1)+1:ℕ)-2 = w-2+2 by dsimp [w];push_cast;ring,
        show 2*↑(2*(N+1):ℕ)-2 = w-2 by dsimp [w];push_cast;ring] at hd
    let C := c w /144
    let A := 3*w*(w+2)
    let B := 2*(w-1)
    have hc : 0<C := by unfold C c;have : 0<w := (by linarith);positivity
    have hA : 0<A := by unfold A;have : 0<w := (by linarith);positivity
    have hB : 0<B := by unfold B;linarith
    refine ⟨C*(A*a+B*b),C*(A*b),?_,mul_neg_of_pos_of_neg hc
      (add_neg (mul_neg_of_pos_of_neg hA ha) (mul_neg_of_pos_of_neg hB hb)),
      mul_neg_of_pos_of_neg hc (mul_neg_of_pos_of_neg hA hb),?_⟩
    · rw [X4,step_eq,serreDIter_two,Nat.mul_succ 2 (N+1)]
      apply (((h.four.scale (w*(w+1)/36)).sub hd).scale (c w)).adjust <;>
        simp only [lam,C,A,B,w] <;> push_cast <;> ring
    · nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hab hA.le) hc.le,
          mul_neg_of_pos_of_neg hc (mul_neg_of_pos_of_neg hB hb)]
#print axioms KK.exact_X4
end
end KK

end

section


open PowerSeries Finset QExpansion
namespace KK
noncomputable section
set_option maxHeartbeats 3500000

def topA : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | m+3 => topA m

theorem Jet.splitTop {m f a b} (hf : Jet m f a b) :
    ∃ (t : ℝ) (g : ℝ⟦X⟧) (d e : ℝ), Jet (m-2) g d e ∧ (m<2 → g=0 ∧ d=0) ∧
       f = t • top m + E₄*g ∧ a=t*topA m+d := by
  induction hf with
  | zero => exact ⟨0,0,0,0,.zero _,fun _ => ⟨rfl,rfl⟩, by simp,by simp⟩
  | one => exact ⟨1,0,0,0,.zero _,fun _ => ⟨rfl,rfl⟩, by simp [top],by simp [topA]⟩
  | e => exact ⟨1,0,0,0,.zero _,fun _ => ⟨rfl,rfl⟩, by simp [top],by simp [topA]⟩
  | ee => exact ⟨1,0,0,0,.zero _,fun _ => ⟨rfl,rfl⟩, by simp [top],by simp [topA]⟩
  | add _ _ ih ig =>
    obtain ⟨s,f,d,e,hf,h0,ef,ea⟩ := ih
    obtain ⟨t,g,u,v,hg,h1,eg,eb⟩ := ig
    refine ⟨s+t,f+g,d+u,e+v,hf.add hg,?_,?_,?_⟩
    · intro h; simp [(h0 h).1,(h1 h).1,(h0 h).2,(h1 h).2]
    · rw [ef,eg,add_smul,mul_add];abel
    · rw [ea,eb];ring
  | scale x _ ih =>
    obtain ⟨s,f,d,e,hf,h0,ef,ea⟩ := ih
    refine ⟨x*s,x • f,x*d,x*e,hf.scale x,?_,?_,?_⟩
    · intro h;simp [(h0 h).1,(h0 h).2]
    · rw [ef,smul_add,smul_smul,mul_smul_comm]
    · rw [ea];ring
  | @four m f a b h _ => exact ⟨0,f,a,b,h,by omega,by simp,by simp⟩
  | @six m f a b _ ih =>
    obtain ⟨s,g,d,e,hg,h0,eg,ea⟩ := ih
    by_cases hm : m<2
    · obtain ⟨rfl,rfl⟩ := h0 hm
      exact ⟨s,0,0,0,.zero _,by omega,by rw [eg,top];simp,by rw [topA,ea]⟩
    · refine ⟨s,E₆*g,d,e,?_,by omega,?_,by rw [topA,ea]⟩
      · rw [show m+3-2=m-2+3 by omega]; exact hg.six
      · rw [eg,top,mul_add,mul_smul_comm,mul_left_comm E₆ E₄]

theorem Jet.zeroA {m a b} (hf : Jet m 0 a b) : a=0 := by
  induction m using Nat.strong_induction_on generalizing a b with
  | h m ih =>
    obtain ⟨s,g,d,u,hg,h0,eg,ea⟩ := hf.splitTop
    obtain ⟨t,x,hx,h1,ex⟩ := split (canonical_Q m)
    have eq : E₄*(s • x - t • g)=s • canonical m := by
      have e : s • canonical m - t • (0:ℝ⟦X⟧) = E₄*(s • x-t • g) := by
        conv_lhs => rw [ex,eg]
        rw [smul_add,smul_add,smul_smul,smul_smul,mul_comm s t,mul_sub,mul_smul_comm,mul_smul_comm]
        abel
      rw [smul_zero,sub_zero] at e; exact e.symm
    have hh : s • x-t • g = 0 := by
      by_cases hm : m<2
      · rw [h1 hm,(h0 hm).1,smul_zero,smul_zero,sub_zero]
      · apply determined ((hx.scale s).sub (hg.Qmem.scale t))
        refine fun n hn => div_four_coeff (N:=m/2) ?_ n (by omega)
        intro n hn
        rw [eq,PowerSeries.coeff_smul,(canonical_normal m).1 n hn,smul_zero]
    rw [hh,mul_zero] at eq
    have hs := congrArg (coeff (m/2)) eq
    rw [_root_.map_zero,PowerSeries.coeff_smul,(canonical_normal m).2,smul_eq_mul,mul_one] at hs
    rw [←hs,zero_smul,zero_add] at eg
    rw [ea,←hs,zero_mul,zero_add]
    by_cases hm : m<2
    · exact (h0 hm).2
    · have gz : g=0 := by
        ext n
        exact div_four_coeff (N:=n+1) (fun j _ => by rw [←eg,_root_.map_zero]) n (by omega)
      rw [gz] at hg
      exact ih (m-2) (by omega) hg

/-- The depth ≤ 1 subspace: omit the E₂² generator. -/
inductive Shallow : ℕ → ℝ⟦X⟧ → Prop where
  | zero (m : ℕ) : Shallow m 0
  | one : Shallow 0 1
  | e : Shallow 1 E₂
  | add {m f g} : Shallow m f → Shallow m g → Shallow m (f+g)
  | scale {m f} (a : ℝ) : Shallow m f → Shallow m (a • f)
  | four {m f} : Shallow m f → Shallow (m+2) (E₄*f)
  | six {m f} : Shallow m f → Shallow (m+3) (E₆*f)

theorem Shallow.jet {m f} (h : Shallow m f) : ∃ b, Jet m f 0 b := by
  induction h with
  | zero => exact ⟨_,.zero _⟩
  | one => exact ⟨_,.one⟩
  | e => exact ⟨_,.e⟩
  | add _ _ ih ig =>
    obtain ⟨_,hf⟩ := ih
    obtain ⟨_,hg⟩ := ig
    exact ⟨_,by simpa only [zero_add] using hf.add hg⟩
  | scale x _ ih =>
    obtain ⟨_,hf⟩ := ih
    exact ⟨_,by simpa only [mul_zero] using hf.scale x⟩
  | four _ ih => obtain ⟨_,hf⟩ := ih; exact ⟨_,hf.four⟩
  | six _ ih => obtain ⟨_,hf⟩ := ih; exact ⟨_,hf.six⟩

theorem Jet.deep {m f a b} (hf : Jet m f a b) (ha : a ≠ 0) : ¬Shallow m f := by
  intro hs
  obtain ⟨_,hh⟩ := hs.jet
  have h := hf.sub hh
  rw [sub_self,sub_zero] at h
  exact ha h.zeroA

theorem exact_X42 (N : ℕ) (hN : 2≤N) : ¬Shallow (2*N+1) (X42 N) := by
  obtain ⟨a,b,h,ha,hb,hab⟩ := exact_X4 (N-1)
  rw [show N-1+1=N by omega] at h
  have hd := h.deriv.scale (6/(4*(N:ℝ)+1))
  rw [show 2*↑(2*N:ℕ)-2=4*(N:ℝ)-2 by push_cast;ring] at hd
  apply hd.deep
  apply ne_of_gt
  apply mul_pos (by positivity)
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  unfold lam
  push_cast
  nlinarith only [ha,hab,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hn) ha.le]

theorem exact_depth {m : ℕ} (hm : 2≤m) (h3 : m≠3) : ¬Shallow m (canonical m) := by
  unfold canonical
  split
  · obtain ⟨a,b,h,ha,_⟩ := exact_X4 (m/2-1)
    rw [show m/2-1+1=m/2 by omega, show 2*(m/2)=m by omega] at h
    exact h.deep ha.ne
  · have h := exact_X42 (m/2) (by omega)
    rwa [show 2*(m/2)+1=m by omega] at h

/-- Exact depth, existence, uniqueness and all positive coefficients in a single statement. -/
theorem kaneko_koike_exact (w : ℕ) (hw : 4≤w) (he : w%2=0) (h6 : w≠6) :
    ∃! f : ℝ⟦X⟧, Q (w/2) f ∧ ¬Shallow (w/2) f ∧ Normal (w/4) f ∧
                         ∀ n, w/4≤n → 0 < coeff n f := by
  rw [show w/4=w/2/2 by omega]
  refine ⟨canonical (w/2), ⟨canonical_Q _,exact_depth (by omega) (by omega),canonical_normal _,
    fun n hn => canonical_pos (by omega) hn⟩,?_⟩
  rintro f ⟨hf,_,h,_⟩
  exact unique hf h

#print axioms KK.Jet.zeroA
#print axioms KK.exact_X42
#print axioms KK.exact_depth
#print axioms KK.kaneko_koike_exact
end
end KK

namespace KK
open PowerSeries
/-- State existence and uniqueness *before* the universal sign assertion. -/
theorem depth_two_complete (w : ℕ) (hw : 4≤w) (he : w%2=0) (h6 : w≠6) :
    (∃! f : ℝ⟦X⟧, Q (w/2) f ∧ ¬Shallow (w/2) f ∧ Normal (w/4) f) ∧
    (∀ f : ℝ⟦X⟧, Q (w/2) f → Normal (w/4) f → ∀ n, w/4≤n → 0 < coeff n f) := by
  constructor
  · rw [show w/4=w/2/2 by omega]
    refine ⟨canonical (w/2), ⟨canonical_Q _,exact_depth (by omega) (by omega),canonical_normal _⟩,?_⟩
    rintro f ⟨hf,_,h⟩
    exact unique hf h
  · exact fun _ hf h _ hn => kaneko_koike_depth_two hw he h6 hf h hn
#print axioms KK.depth_two_complete
end KK

end
