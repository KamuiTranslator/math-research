
-- Import the author's actual series and third-order theorem, without replacement.
import UncertaintyPrinciple.G

open Finset PowerSeries ArithmeticFunction QExpansion KanekoZagier
open scoped sigma
namespace UncertaintyPrinciple
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

private theorem sigma_gap (m : ℕ) : (m : ℝ) * (σ 1 m : ℝ) ≤ (σ 3 m : ℝ) := by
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

private def pref (w n : ℝ) := 12*n+w+16
private def den (n : ℝ) := 12*n*(n+1)
private def wholeKernel (w : ℝ) (n j : ℕ) : ℝ :=
  pref w n * K₃ w (alphaOdeG w) 0 n j - den n * K₂ w (alphaG w) n j

private def polyB (w j r : ℝ) :=
  15*(w+4)*(w+6)*(4*j^2+20*j*r+16*r^2+(w+16)*r)
private def polyP (w j r : ℝ) :=
  (w+4)*(24*j^3 + 6*j^2*(w+6+2*(w+28)*r)
    + 6*j*r*((2*w^2+44*w+292)*(r-1)+w^2+33*w+282)
    + r^2*(w^3+30*w^2+344*w+1440)+12*r^3*(w^2+21*w+120))

private theorem kernel_pos_all {w : ℝ} (hw : 0 ≤ w) {n j : ℕ} (hj : j < n) :
    0 < wholeKernel w n j := by
  let r : ℝ := ((n-j : ℕ) : ℝ)
  have hr : 1 ≤ r := by dsimp [r]; exact_mod_cast (show 1 ≤ n-j by omega)
  have hr0 : 0 < r := by linarith
  have hr1 : 0 ≤ r-1 := by linarith
  have hrj : r = (n : ℝ)-j := Nat.cast_sub hj.le
  have hk : wholeKernel w n j =
      polyP w j r * (σ 1 (n-j) : ℝ) +
      polyB w j r * ((σ 3 (n-j) : ℝ) - r * (σ 1 (n-j) : ℝ)) := by
    rw [wholeKernel, K₃_G, K₂_G, hrj]
    unfold polyP polyB pref den
    ring
  rw [hk]
  have hP : 0 < polyP w j r := by unfold polyP; positivity
  have hB : 0 < polyB w j r := by unfold polyB; positivity
  exact add_pos_of_pos_of_nonneg (mul_pos hP (sigma_pos (by omega)))
    (mul_nonneg hB.le (sub_nonneg.mpr (sigma_gap (n-j))))

private theorem step_eq_all (w : ℝ) (f : ℝ⟦X⟧) (n : ℕ)
    (hode : L₃ w (alphaOdeG w) 0 f = 0) :
    den n * coeff n (gtildeStep w f) =
    cG w * ∑ j ∈ range n, wholeKernel w n j * coeff j f := by
  have hlin : κ₃ w (alphaOdeG w) 0 n * coeff n f +
      ∑ j ∈ range n, K₃ w (alphaOdeG w) 0 n j * coeff j f = 0 := by
    rw [← coeff_L₃, hode, _root_.map_zero]
  have he : pref w n * κ₃ w (alphaOdeG w) 0 n = den n * κ₂ w (alphaG w) n := by
    rw [κ₃_G, κ₂_G, pref, den]
    ring
  have hsum : (∑ j ∈ range n, wholeKernel w n j * coeff j f) =
      pref w n * (∑ j ∈ range n, K₃ w (alphaOdeG w) 0 n j * coeff j f) -
      den n * (∑ j ∈ range n, K₂ w (alphaG w) n j * coeff j f) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by unfold wholeKernel; ring
  rw [coeff_gtildeStep, hsum,
    show (∑ j ∈ range n, K₃ w (alphaOdeG w) 0 n j * coeff j f) =
      -(κ₃ w (alphaOdeG w) 0 n * coeff n f) by linarith only [hlin],
    show pref w n * -(κ₃ w (alphaOdeG w) 0 n * coeff n f) =
       -(den n * κ₂ w (alphaG w) n * coeff n f) by rw [mul_neg, ← mul_assoc, he]]
  ring

private theorem strict_successor (N : ℕ) (ih : ∀ n, 0 ≤ coeff n (gtildeSeries N))
    (n : ℕ) : 0 < coeff n (gtildeSeries (N+1)) := by
  by_cases hz : n = 0
  · subst n; exact coeff_gtildeSeries_zero_pos _
  have hn : 0 < n := Nat.pos_of_ne_zero hz
  have hw : 0 ≤ 4*(N : ℝ) := by positivity
  have hd : 0 < den n := by unfold den; positivity
  rw [gtildeSeries_succ]
  apply pos_of_mul_pos_right _ hd.le
  rw [step_eq_all _ _ _ (mldeG N)]
  refine mul_pos (cG_pos hw) (Finset.sum_pos' ?_ ?_)
  · intro j hj
    exact mul_nonneg (kernel_pos_all hw (Finset.mem_range.mp hj)).le (ih j)
  · exact ⟨0, Finset.mem_range.mpr hn,
      mul_pos (kernel_pos_all hw hn) (coeff_gtildeSeries_zero_pos N)⟩

theorem coeff_gtildeSeries_nonneg_all (N n : ℕ) : 0 ≤ coeff n (gtildeSeries N) := by
  induction N generalizing n with
  | zero => rw [gtildeSeries_zero]; exact coeff_gtilde₀_nonneg n
  | succ N ih => exact (strict_successor N ih n).le

theorem coeff_gtildeSeries_strict (N : ℕ) (hN : 0 < N) (n : ℕ) :
    0 < coeff n (gtildeSeries N) := by
  cases N with
  | zero => omega
  | succ N => exact strict_successor N (coeff_gtildeSeries_nonneg_all N) n

#print axioms UncertaintyPrinciple.mldeG
#print axioms UncertaintyPrinciple.coeff_gtildeSeries_nonneg_all
#print axioms UncertaintyPrinciple.coeff_gtildeSeries_strict
#check UncertaintyPrinciple.coeff_gtildeSeries_strict
end
end UncertaintyPrinciple
