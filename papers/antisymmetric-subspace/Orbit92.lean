import HS92

open Matrix Complex Finset
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SC92
set_option maxHeartbeats 1400000

namespace OrbitProof
variable {A : Type} [Fintype A] [DecidableEq A]

omit [Fintype A] in
private theorem f_entry (i j k l : A) :
    F A (i,j) (k,l) = (1 : Matrix A A ℂ) j k * (1 : Matrix A A ℂ) i l := by
  by_cases h : i = l <;> simp [F, Matrix.one_apply, h]

omit [Fintype A] in
private theorem one_star (i j : A) :
    conj ((1 : Matrix A A ℂ) i j) = (1 : Matrix A A ℂ) j i := by
  simp [Matrix.one_apply, apply_ite, eq_comm]

private def linearPart (U : Matrix A A ℂ) := F A * ((1 : Matrix A A ℂ) ⊗ₖ Uᴴ)

private theorem lin_entry (U : Matrix A A ℂ) (i j k l : A) :
    linearPart U (i,j) (k,l) = (1 : Matrix A A ℂ) j k * conj (U l i) := by
  have eq (v : A × A) : (i,j) = v.swap ↔ v = (j,i) :=
    ⟨fun h => by simpa using congrArg Prod.swap h.symm, fun h => by simp [h]⟩
  simp only [linearPart, Matrix.mul_apply, F, Matrix.of_apply, eq, ite_mul, one_mul,
    zero_mul, Fintype.sum_ite_eq', kronecker_apply, Matrix.conjTranspose_apply, Complex.star_def]

private theorem swap_center (U : Matrix A A ℂ) (a : ℂ) :
    swapU (U - a • (1 : Matrix A A ℂ)) =
      swapU U - a • linearPart U - conj a • (linearPart U)ᴴ + (a * conj a) • F A := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [swapU, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, map_sub, map_mul, f_entry, lin_entry, Matrix.conjTranspose_apply,
    Complex.star_def, starRingEnd_self_apply, one_star]
  ring

omit [Fintype A] in
private theorem subtract_base (U : Matrix A A ℂ) :
    orbit U - p0 A = (2:ℂ)⁻¹ • (F A - swapU U) := by
  rw [orbit, p0, ← smul_sub]
  congr 1
  abel

theorem centered_trace {T : Op A} (n : normal T) (U : Matrix A A ℂ) (a : ℂ) :
    (Tᴴ * (orbit U - p0 A)).trace =
      -(2:ℂ)⁻¹ * (Tᴴ * swapU (U - a • (1 : Matrix A A ℂ))).trace := by
  have tf : (T * F A).trace = 0 := by
    rw [← SC89.part_tr, n.2.2, trace_zero]
  have tl : (T * linearPart U).trace = 0 := by
    rw [linearPart, ← Matrix.mul_assoc, SC89.part_prod, n.2.2, zero_mul, trace_zero]
  have tr : (T * (linearPart U)ᴴ).trace = 0 := by
    have h := congrArg star tl
    rw [← trace_conjTranspose, conjTranspose_mul, n.1.eq, trace_mul_comm, star_zero] at h
    exact h
  simp only [subtract_base, n.1.eq, swap_center, mul_sub, mul_add, mul_smul_comm,
    trace_sub, trace_add, trace_smul, smul_eq_mul, tf, tl, tr]
  ring

omit [DecidableEq A] in
private theorem trace_norm (U : Matrix A A ℂ) :
    (Uᴴ * U).trace = (hs2 U : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, hs2, Complex.ofReal_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [mul_comm, Complex.mul_conj]

omit [DecidableEq A] in
private theorem hs2_swap (U : Matrix A A ℂ) : hs2 (swapU U) = (hs2 U)^2 := by
  simp only [hs2, swapU, Matrix.of_apply, Fintype.sum_prod_type, map_mul,
    Complex.normSq_conj, ← Finset.mul_sum, ← Finset.sum_mul, pow_two]
  rw [sum_comm]

omit [DecidableEq A] in
theorem hs_swap (U : Matrix A A ℂ) : hs (swapU U) = hs2 U := by
  rw [hs, hs2_swap, Real.sqrt_sq]
  rw [← hs_sq]
  exact sq_nonneg _

omit [Fintype A] [DecidableEq A] in
private theorem swap_herm (U : Matrix A A ℂ) : (swapU U)ᴴ = swapU U := by
  ext i j
  simp [swapU, mul_comm]

omit [Fintype A] in
private theorem f_eq : F A = swapU (1 : Matrix A A ℂ) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [f_entry, swapU, Matrix.of_apply, one_star]

private theorem swap_f (U : Matrix A A ℂ) :
    (swapU U * F A).trace = U.trace * conj U.trace := by
  have h (i : A × A) : (swapU U * F A) i i = swapU U i i.swap := by
    simp [Matrix.mul_apply, F]
  simp only [Matrix.trace, Matrix.diag_apply, h, Fintype.sum_prod_type, Prod.swap_prod_mk]
  simp only [swapU, Matrix.of_apply, map_sum, Finset.sum_mul_sum]
  rw [sum_comm]

private theorem hs_unit {U : Matrix A A ℂ} (u : unit U) :
    hs2 U = (Fintype.card A : ℝ) := by
  apply Complex.ofReal_injective
  rw [← trace_norm, u.1, trace_one, Complex.ofReal_natCast]

private theorem swap_norm_tr {U : Matrix A A ℂ} (u : unit U) :
    (swapU U * swapU U).trace = (Fintype.card A : ℂ)^2 := by
  have h := trace_norm (swapU U)
  rw [swap_herm, hs2_swap, hs_unit u, Complex.ofReal_pow, Complex.ofReal_natCast] at h
  exact h

private theorem center_norm {U : Matrix A A ℂ} (u : unit U) {a : ℂ}
    (ha : U.trace = (Fintype.card A : ℂ) * a) :
    (hs2 (U - a • (1 : Matrix A A ℂ)) : ℂ) =
      (Fintype.card A : ℂ) * (1 - a * conj a) := by
  rw [← trace_norm, conjTranspose_sub, conjTranspose_smul, conjTranspose_one]
  simp only [sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, u.1,
    trace_sub, trace_one, trace_smul, trace_conjTranspose, Complex.star_def, smul_eq_mul,
    ha, map_mul, map_natCast]
  ring

private theorem distance_sq {U : Matrix A A ℂ} (u : unit U) {a : ℂ}
    (ha : U.trace = (Fintype.card A : ℂ) * a) :
    hs2 (F A - swapU U) =
      2 * (Fintype.card A : ℝ) * hs2 (U - a • (1 : Matrix A A ℂ)) := by
  have fh : (F A)ᴴ = F A := by rw [f_eq, swap_herm]
  have ff : (F A * F A).trace = (Fintype.card A : ℂ)^2 := by
    rw [f_eq]
    exact swap_norm_tr (by simp [unit])
  apply Complex.ofReal_injective
  rw [← trace_norm, conjTranspose_sub, fh, swap_herm, sub_mul, mul_sub, mul_sub,
    trace_sub, trace_sub, trace_sub, ff, swap_norm_tr u, trace_mul_comm (F A), swap_f, ha]
  simp only [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_ofNat, center_norm u ha,
    map_mul, map_natCast]
  ring

theorem distance {U : Matrix A A ℂ} (u : unit U) {a : ℂ}
    (ha : U.trace = (Fintype.card A : ℂ) * a) :
    hs (orbit U - p0 A)^2 =
      (Fintype.card A : ℝ) / 2 * hs2 (U - a • (1 : Matrix A A ℂ)) := by
  rw [subtract_base, hs_smul, mul_pow, hs_sq, distance_sq u ha, norm_inv]
  norm_num
  ring

end OrbitProof
open OrbitProof

theorem orbit_quad {A : Type} [Fintype A] [DecidableEq A] (hm : 2 ≤ Fintype.card A)
    {T : Op A} (n : normal T) {U : Matrix A A ℂ} (u : unit U) :
    |(Tᴴ * (orbit U - p0 A)).trace.re| ≤ hs T * (hs (orbit U - p0 A))^2 := by
  let a := U.trace / (Fintype.card A : ℂ)
  have ha : U.trace = (Fintype.card A : ℂ) * a := by
    exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))).symm
  let D := U - a • (1 : Matrix A A ℂ)
  have ic : |(Tᴴ * swapU D).trace.re| ≤ hs T * hs2 D := by
    rw [← hs_swap]
    exact hs_inner T _
  have hr : (2:ℝ) ≤ Fintype.card A := by exact_mod_cast hm
  have hD : 0 ≤ hs2 D := by rw [← hs_sq]; exact sq_nonneg _
  rw [centered_trace n U a, distance u ha]
  change |(-(2:ℂ)⁻¹ * (Tᴴ * swapU D).trace).re| ≤ hs T * (_ * hs2 D)
  have he (z : ℂ) : |(-(2:ℂ)⁻¹ * z).re| = |z.re| / 2 := by
    rw [neg_mul, Complex.neg_re, abs_neg, mul_comm, ← div_eq_mul_inv]
    simp [abs_div]
  rw [he]
  nlinarith only [ic, mul_nonneg (sub_nonneg.mpr (show (1:ℝ) ≤ Fintype.card A by linarith))
    (mul_nonneg (hs_nonneg T) hD)]

#print axioms orbit_quad
end SC92
end
