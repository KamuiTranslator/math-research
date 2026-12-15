import Wick92
open Matrix Complex Finset
open scoped MatrixOrder ComplexOrder ComplexConjugate
noncomputable section
namespace SC92
variable {A : Type} [Fintype A] [DecidableEq A]

omit [DecidableEq A] in
theorem comp_flip_diag_zero {M : Op A} (hf : SC89.flipW M = -M) (x : A → ℂ) :
    star x ⬝ᵥ (SC89.comp M x) *ᵥ x = 0 := by
  let z : A × A → ℂ := fun i => x i.1 * x i.2
  have e : SC89.q (SC89.flipW M) z = SC89.q M z := by
    simp only [SC89.q, Fintype.sum_prod_type, SC89.flipW, Matrix.of_apply, Prod.swap_prod_mk, z]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    rw [mul_comm (x j) (x i), mul_comm (x l) (x k)]
  have neg : SC89.q M z = -SC89.q M z := by
    calc
      _ = SC89.q (SC89.flipW M) z := e.symm
      _ = _ := by simp only [hf, SC89.q, Matrix.neg_apply, mul_neg, sum_neg_distrib]
  rw [← SC89.q_dot, ← SC89.pairEval]
  exact (mul_eq_zero.mp (show (2:ℂ) * SC89.q M z = 0 by
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp neg)).resolve_left (by norm_num)

omit [DecidableEq A] in
theorem normM_herm_trace {B : Matrix A A ℂ} (h : B.IsHermitian) :
    normM B = (B * B).trace := by
  calc
    normM B = (B * Bᴴ).trace := by
      simp only [normM, Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply,
        Complex.star_def]
    _ = _ := by rw [h.eq]

theorem orth_compression_cost {B : Matrix A A ℂ} (hB : B.IsHermitian)
    (x : A → ℂ) (hx : vsq x = 1) (hz : star x ⬝ᵥ B *ᵥ x = 0) :
    normM B - 2 * normV (B *ᵥ x) =
      normM ((1 - vecMulVec x (star x)) * B * (1 - vecMulVec x (star x))) := by
  let P := vecMulVec x (star x)
  let Q := 1 - P
  have u : star x ⬝ᵥ x = 1 := by
    rw [dotProduct_comm]
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.mul_conj,
      ← Complex.ofReal_sum]
    change (vsq x : ℂ) = 1
    rw [hx, Complex.ofReal_one]
  have pp : P * P = P := by
    unfold P
    rw [mul_vecMulVec, vecMulVec_mulVec]
    ext i j
    simp [vecMulVec_apply, u]
  have pbp : P * B * P = 0 := by
    unfold P
    rw [Matrix.mul_assoc, mul_vecMulVec, mul_vecMulVec, vecMulVec_mulVec]
    ext i j
    simp [vecMulVec_apply, hz]
  have hQ : Q.IsHermitian :=
    Matrix.isHermitian_one.sub (posSemidef_vecMulVec_self_star x).isHermitian
  have qq : Q * Q = Q := by
    unfold Q
    rw [sub_mul, one_mul, mul_sub, mul_one, pp, sub_self, sub_zero]
  have hZ : (Q * B * Q).IsHermitian := by
    change (Q * B * Q)ᴴ = _
    rw [conjTranspose_mul, conjTranspose_mul, hQ.eq, hB.eq, Matrix.mul_assoc]
  have tn : (B * B * P).trace = normV (B *ᵥ x) := by
    have hv : normV (B *ᵥ x) = star (B *ᵥ x) ⬝ᵥ (B *ᵥ x) := by
      rw [dotProduct_comm]
      rfl
    unfold P
    rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm, hv, star_mulVec, hB.eq,
      ← dotProduct_mulVec, mulVec_mulVec]
  have t' : (B * P * B).trace = normV (B *ᵥ x) := by
    rw [trace_mul_cycle, tn]
  have z : B * P * B * P = 0 := by
    rw [Matrix.mul_assoc B P B, Matrix.mul_assoc B (P * B) P, pbp, mul_zero]
  have sq : Q * B * Q * (Q * B * Q) = Q * (B * Q * B) * Q := by
    rw [← Matrix.mul_assoc (Q * B * Q) (Q * B) Q,
        ← Matrix.mul_assoc (Q * B * Q) Q B, Matrix.mul_assoc (Q * B) Q Q, qq]
    simp only [Matrix.mul_assoc]
  rw [normM_herm_trace hB, normM_herm_trace hZ, sq, trace_mul_cycle, qq,
    trace_mul_comm Q (B * Q * B)]
  simp only [Q, mul_sub, mul_one, sub_mul, trace_sub, z, trace_zero, tn, t']
  ring

theorem cost_eq {M : Op A} (h : normal M) (x : A → ℂ) (hx : vsq x = 1) :
    cost M x = normM ((1 - vecMulVec x (star x)) * SC89.comp M x *
      (1 - vecMulVec x (star x))) :=
  orth_compression_cost (SC89.compHerm h.1 x) x hx (comp_flip_diag_zero h.2.1 x)

#print axioms cost_eq
end SC92
end
