import Nearest92
import Off92
import Orth92
import Comp92
import SymIn92
import Four92
import Six92

noncomputable section
open Matrix Complex Finset
open scoped ComplexOrder MatrixOrder ComplexConjugate
namespace SC92
variable {A : Type} [Fintype A] [DecidableEq A]
set_option maxHeartbeats 2200000

theorem moment (w : Wick A) (hm : 2 ≤ Fintype.card A) {M : Op A} (h : normal M) :
    ((Fintype.card A:ℂ)+1)*((Fintype.card A:ℂ)+2)*w.E (cost M) =
      normM M + normM (ptr M) := by
  have sym : ∀ i j, symIn M i j = symIn M i j.swap := by
    intro i j
    simp [symIn,add_comm]
  have a := four_contract w M
  have b := six_contract w (symIn M) sym
  simp_rw [sym_cubic, sym_norm h, sym_ptr h] at b
  let f := fun x => normM (SC89.comp M x)
  let g := fun x => normV (SC89.comp M x *ᵥ x)
  have eq : cost M = f - (2:ℂ) • g := rfl
  rw [eq,map_sub,map_smul,smul_eq_mul]
  have hn : (Fintype.card A : ℂ) ≠ 0 := by
    exact_mod_cast (show Fintype.card A ≠ 0 by omega)
  apply mul_left_cancel₀ hn
  unfold f g
  linear_combination ((Fintype.card A : ℂ)+2)*a - 2*b

theorem detect (w : Wick A) (hm : 2 ≤ Fintype.card A) {M : Op A}
    (h : normal M) {b : ℝ} (hb : 0 ≤ b) (ho : orthCtl M b) :
    hs M ≤ 2 * (Fintype.card A : ℝ) * Real.sqrt (Fintype.card A : ℝ) * b := by
  let m := (Fintype.card A : ℝ)
  have ml : 2 ≤ m := by unfold m; exact_mod_cast hm
  have h1 := w.bounded (cost M) (m*b^2) (fun x hx => by rw [cost_eq h x hx]; exact orth_bound h hb ho x hx)
  have f : (m+1)*(m+2)*(w.E (cost M)).re = hs2 M + hs2 (ptr M) := by
    have v := congrArg Complex.re (moment w hm h)
    norm_num [Complex.mul_re, Complex.mul_im, normM_re] at v
    exact v
  have t := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (m+1)*(m+2) by nlinarith)
  rw [f,←hs_sq,←hs_sq] at t
  have u : (m+1)*(m+2) ≤ 4*m^2 := by nlinarith
  change hs M ≤ 2*m*Real.sqrt m*b
  have mp : 0 ≤ m := by linarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by linarith : 0 ≤ m)]
  nlinarith only [t, sq_nonneg (hs (ptr M)), mul_le_mul_of_nonneg_right u
    (show 0 ≤ m*b^2 from mul_nonneg (by linarith) (sq_nonneg _))]

theorem upper (w : Wick A) (hm : 2 ≤ Fintype.card A) :
    localBound A (2 * (Fintype.card A:ℝ) * Real.sqrt (Fintype.card A:ℝ)) := by
  let c := 2 * (Fintype.card A:ℝ) * Real.sqrt (Fintype.card A:ℝ)
  have cn : 0 ≤ c := by unfold c; positivity
  refine ⟨cn,1/(2*(c+1)),by positivity,?_⟩
  intro P hp hn hr e he
  let d := hs (P - p0 A)
  have dn : 0 ≤ d := hs_nonneg _
  obtain ⟨tri,ctl⟩ := off_bound hp he
  have t := detect w hm (nearest_normal hp hn)
    (show 0 ≤ e/2 + d^2 by have := he.1; positivity) ctl
  have s : d ≤ c * (e/2 + d^2) + d^2 := tri.trans (add_le_add_left t _)
  have r : d*(2*(c+1)) < 1 := (lt_div_iff₀ (by positivity)).mp hr
  change d ≤ c*e
  nlinarith only [s,mul_le_mul_of_nonneg_right r.le dn]

#print axioms moment
#print axioms detect
#print axioms upper
end SC92
end
