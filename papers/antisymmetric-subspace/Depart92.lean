import HS92

open Matrix Finset
open scoped ComplexConjugate Matrix.Norms.Frobenius

noncomputable section
namespace SC92

variable {A : Type} [Fintype A] [DecidableEq A]
set_option maxHeartbeats 1600000

omit [DecidableEq A] in
private theorem self_trace_depart (T : Op A) : (Tᴴ * T).trace.re = hs T ^ 2 := by
  rw [hs_sq]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, Complex.re_sum, hs2]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]

/-- A quadratic bound on the normal component of an orbit displacement
forces a linear separation from a perturbation in the normal direction. -/
theorem depart {P T : Op A} {U : Matrix A A ℂ} {t : ℝ}
    (ht : 0 < t) (ht' : t * hs T ≤ 1/16)
    (err : hs ((P - p0 A) - (t:ℂ) • T) ≤ t * hs T / 4)
    (bd : |(Tᴴ * (orbit U - p0 A)).trace.re| ≤ hs T * hs (orbit U - p0 A)^2) :
    t * hs T / 2 ≤ hs (P - orbit U) := by
  let D := (P - p0 A) - (t:ℂ) • T
  let Z := orbit U - p0 A
  let R := P - orbit U
  change hs D ≤ t * hs T / 4 at err
  change |(Tᴴ * Z).trace.re| ≤ hs T * hs Z ^ 2 at bd
  change t * hs T / 2 ≤ hs R
  by_contra! hr
  have hn : 0 < t * hs T := by linarith only [hr, hs_nonneg R]
  have htT : 0 < hs T := pos_of_mul_pos_right hn ht.le
  have hz : hs Z ≤ 2 * (t * hs T) := by
    have e : (t:ℂ) • T + D + -R = Z := by
      dsimp only [D, R, Z]
      abel
    have h₁ := hs_tri ((t:ℂ) • T + D) (-R)
    have h₂ := hs_tri ((t:ℂ) • T) D
    have negR : hs (-R) = hs R := by rw [hs_frob, hs_frob, norm_neg]
    rw [e, negR] at h₁
    rw [hs_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] at h₂
    linarith only [h₁, h₂, err, hr, hn]
  have hz₂ : hs Z ^ 2 ≤ t * hs T / 4 := by
    calc
      _ ≤ (2 * (t * hs T)) ^ 2 := pow_le_pow_left₀ (hs_nonneg Z) hz _
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left ht' hn.le]
  have dec : (t:ℂ) • T = Z + R - D := by
    dsimp only [Z, R, D]
    abel
  have pairing := congrArg (fun X : Op A => (Tᴴ * X).trace.re) dec
  simp only [mul_smul_comm, Matrix.trace_smul, smul_eq_mul, mul_sub, mul_add,
    Matrix.trace_sub, Matrix.trace_add, Complex.sub_re, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, self_trace_depart] at pairing
  have hd := (abs_le.mp (hs_inner T D)).1
  have hR := (abs_le.mp (hs_inner T R)).2
  have hZ := (abs_le.mp bd).2
  linarith only [pairing, hd, hR, hZ, mul_lt_mul_of_pos_left hr htT,
    mul_le_mul_of_nonneg_left err htT.le, mul_le_mul_of_nonneg_left hz₂ htT.le]

#print axioms depart
end SC92
end
