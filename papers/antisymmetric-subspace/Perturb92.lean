import Off92

open Matrix Finset
open scoped ComplexConjugate
noncomputable section
namespace SC92

variable {A : Type} [Fintype A] [DecidableEq A]

namespace PerturbProof

omit [DecidableEq A] in
private theorem q_sub (X Y : Op A) (x y : A → ℂ) :
    prodQ (X - Y) x y = prodQ X x y - prodQ Y x y := by
  simp only [prodQ, SC89.q, Matrix.sub_apply, mul_sub, sum_sub_distrib, Complex.sub_re]

omit [DecidableEq A] in
private theorem dot_self (x : A → ℂ) (hx : vsq x = 1) : star x ⬝ᵥ x = 1 := by
  rw [← Complex.ofReal_one, ← hx]
  simp only [vsq, Complex.ofReal_sum, dotProduct, Pi.star_apply, Complex.star_def]
  exact sum_congr rfl fun i _ => by rw [mul_comm, Complex.mul_conj]

omit [DecidableEq A] in
private theorem q_smul (t : ℝ) (X : Op A) (x y : A → ℂ) :
    prodQ ((t : ℂ) • X) x y = t * prodQ X x y := by
  unfold prodQ
  rw [SC89.q_dot, smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, SC89.q_dot]

/-- Evaluation of the antisymmetric projection on a unit product vector. -/
theorem p0_eval (x y : A → ℂ) (hx : vsq x = 1) (hy : vsq y = 1) :
    prodQ (p0 A) x y = (1 - Complex.normSq (star x ⬝ᵥ y)) / 2 := by
  have hconj : star y ⬝ᵥ x = conj (star x ⬝ᵥ y) := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, map_sum, map_mul,
      starRingEnd_self_apply]
    exact sum_congr rfl fun i _ => mul_comm _ _
  let v : A × A → ℂ := fun i => x i.1 * y i.2
  have fv : F A *ᵥ v = fun i => y i.1 * x i.2 := by
    funext i
    have eq (k : A × A) : i = k.swap ↔ k = i.swap :=
      ⟨fun h => by rw [h, Prod.swap_swap], fun h => by rw [h, Prod.swap_swap]⟩
    simp only [mulVec, dotProduct, F, Matrix.of_apply, eq, ite_mul, one_mul, zero_mul,
      Fintype.sum_ite_eq', v, Prod.fst_swap, Prod.snd_swap]
    rw [mul_comm]
  have split (z w : A → ℂ) :
      star v ⬝ᵥ (fun i => z i.1 * w i.2) = (star x ⬝ᵥ z) * (star y ⬝ᵥ w) := by
    simp only [dotProduct, v, Pi.star_apply, star_mul, Fintype.sum_prod_type, Finset.sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have vn : star v ⬝ᵥ v = 1 := by
    change star v ⬝ᵥ (fun i => x i.1 * y i.2) = 1
    rw [split, dot_self x hx, dot_self y hy, one_mul]
  change (SC89.q (p0 A) v).re = _
  rw [SC89.q_dot, p0, smul_mulVec, sub_mulVec, one_mulVec, dotProduct_smul,
    smul_eq_mul, dotProduct_sub, vn, fv, split, hconj, Complex.mul_conj]
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

end PerturbProof

open PerturbProof

theorem perturb {P T : Op A} {t b : ℝ} (ht : 0 < t) (hb : 0 < b)
    (htest : allCtl T b) (he : hs ((P - p0 A) - (t : ℂ) • T) ≤ t*b) :
    excess P (4*t*b) := by
  refine ⟨mul_nonneg (mul_nonneg (by norm_num) ht.le) hb.le, ?_⟩
  intro x y hx hy
  have rem := (abs_le.mp ((hs_prodQ _ x y hx hy).trans he)).2
  rw [q_sub, q_sub, q_smul, p0_eval x y hx hy] at rem
  have main := mul_le_mul_of_nonneg_left (abs_le.mp (htest x y hx hy)).2 ht.le
  linarith only [rem, main, Complex.normSq_nonneg (star x ⬝ᵥ y)]

theorem perturb_radius {P T : Op A} {t : ℝ} (ht : 0 < t)
    (he : hs ((P - p0 A) - (t : ℂ) • T) ≤ t * hs T / 4) :
    hs (P - p0 A) ≤ 2 * t * hs T := by
  have tri := hs_tri ((t : ℂ) • T) ((P - p0 A) - (t : ℂ) • T)
  rw [add_sub_cancel, hs_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] at tri
  linarith only [tri, he, mul_nonneg ht.le (hs_nonneg T)]

#print axioms perturb
#print axioms perturb_radius
end SC92
end
