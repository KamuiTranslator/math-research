import SLib92
open Matrix Complex Finset
open scoped ComplexConjugate Matrix.Norms.Frobenius
noncomputable section
namespace SC92

variable {A : Type} [Fintype A]

theorem hs_frob (X : Matrix A A ℂ) : hs X = ‖X‖ := by
  rw [Matrix.frobenius_norm_def, hs, hs2, Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.normSq_eq_norm_sq]
  simpa only [Nat.cast_ofNat] using (Real.rpow_natCast ‖X i j‖ 2).symm

theorem hs_nonneg (X : Matrix A A ℂ) : 0 ≤ hs X := Real.sqrt_nonneg _

theorem hs_sq (X : Matrix A A ℂ) : hs X ^ 2 = hs2 X :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)

theorem hs_tri (X Y : Matrix A A ℂ) : hs (X+Y) ≤ hs X + hs Y := by
  simp only [hs_frob]
  exact norm_add_le X Y

theorem hs_mul [DecidableEq A] (X Y : Matrix A A ℂ) : hs (X*Y) ≤ hs X * hs Y := by
  simp only [hs_frob]
  exact norm_mul_le X Y

theorem hs_smul (c : ℂ) (X : Matrix A A ℂ) : hs (c • X) = ‖c‖ * hs X := by
  simp only [hs_frob]
  exact norm_smul c X

theorem hs_inner (X Y : Matrix A A ℂ) : |(Xᴴ * Y).trace.re| ≤ hs X * hs Y := by
  have he : (Xᴴ * Y).trace = ∑ p : A × A, conj (X p.1 p.2) * Y p.1 p.2 := by
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply,
      Complex.star_def, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  rw [he]
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  simp only [norm_mul, norm_conj]
  apply le_of_sq_le_sq _ (mul_nonneg (hs_nonneg X) (hs_nonneg Y))
  rw [mul_pow, hs_sq, hs_sq]
  simpa only [Fintype.sum_prod_type, Complex.sq_norm, hs2] using
    Finset.sum_mul_sq_le_sq_mul_sq univ
      (fun p : A × A => ‖X p.1 p.2‖) (fun p => ‖Y p.1 p.2‖)

theorem hs_prodQ (X : Op A) (x y : A → ℂ) (hx : vsq x = 1) (hy : vsq y = 1) :
    |prodQ X x y| ≤ hs X := by
  let z : A × A → ℂ := fun i => x i.1 * y i.2
  let M : Op A := Matrix.of fun i j => z i * conj (z j)
  have hz : ∑ i, Complex.normSq (z i) = 1 := by
    simp only [z, Fintype.sum_prod_type, map_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    change vsq x * vsq y = 1
    rw [hx, hy, one_mul]
  have hm : hs M = 1 := by
    simp only [hs, hs2, M, Matrix.of_apply, map_mul, Complex.normSq_conj,
      ← Finset.mul_sum, hz, mul_one, Real.sqrt_one]
  have he : (Mᴴ * X).trace = SC89.q X z := by
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply,
      Complex.star_def, M, Matrix.of_apply, map_mul, starRingEnd_self_apply, SC89.q]
    rw [Finset.sum_comm]
  have h := hs_inner M X
  rw [he, hm, one_mul] at h
  exact h

end SC92
end
