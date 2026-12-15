import HS92

open Matrix Complex Finset
open scoped ComplexConjugate Matrix.Norms.Frobenius Kronecker
noncomputable section
namespace SC92
variable {A : Type} [Fintype A] [DecidableEq A]

namespace Alignment

omit [DecidableEq A] in
private theorem hs2_trace (Z : Matrix A A ℂ) : hs2 Z = (Z * Zᴴ).trace.re := by
  simp only [hs2, Matrix.trace, diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, Complex.re_sum, Complex.mul_conj, Complex.ofReal_re]

private theorem compact_unit : IsCompact {U : Matrix A A ℂ | unit U} := by
  have c : Continuous (fun U : Matrix A A ℂ => U) := continuous_id
  have h₁ : IsClosed {U : Matrix A A ℂ | Uᴴ * U = 1} :=
    isClosed_eq (c.matrix_conjTranspose.matrix_mul c) continuous_const
  have h₂ : IsClosed {U : Matrix A A ℂ | U * Uᴴ = 1} :=
    isClosed_eq (c.matrix_mul c.matrix_conjTranspose) continuous_const
  refine (isCompact_closedBall (0 : Matrix A A ℂ) (Real.sqrt (Fintype.card A))).of_isClosed_subset
    (h₁.inter h₂) ?_
  intro U hu
  change unit U at hu
  rw [Metric.mem_closedBall, dist_zero_right, ← hs_frob, hs, hs2_trace, hu.2,
    Matrix.trace_one, Complex.natCast_re]

private theorem closest (P : Op A) :
    ∃ U : Matrix A A ℂ, unit U ∧ ∀ V : Matrix A A ℂ, unit V →
      hs (P - orbit U) ≤ hs (P - orbit V) := by
  have c : Continuous (fun U : Matrix A A ℂ => U) := continuous_id
  have cs : Continuous (fun U : Matrix A A ℂ => swapU U) := by
    refine continuous_matrix fun i j => ?_
    exact (c.matrix_elem i.2 j.1).mul (Complex.continuous_conj.comp (c.matrix_elem j.2 i.1))
  have co : Continuous (fun U : Matrix A A ℂ => orbit U) :=
    (continuous_const (y := (2:ℂ)⁻¹)).smul ((continuous_const (y := (1 : Op A))).sub cs)
  have cf : Continuous (fun U : Matrix A A ℂ => hs (P - orbit U)) := by
    simp only [hs_frob]
    exact (continuous_const.sub co).norm
  obtain ⟨U,hu,hmin⟩ := compact_unit.exists_isMinOn
    ⟨1, show unit (1 : Matrix A A ℂ) by simp [unit]⟩ cf.continuousOn
  exact ⟨U,hu,fun V hv => hmin hv⟩

private theorem unit_mul {U V : Matrix A A ℂ} (hu : unit U) (hv : unit V) :
    unit (U * V) := by
  unfold unit
  rw [conjTranspose_mul]
  constructor
  · rw [← Matrix.mul_assoc, Matrix.mul_assoc Vᴴ, hu.1, mul_one, hv.1]
  · rw [← Matrix.mul_assoc, Matrix.mul_assoc U, hv.2, mul_one, hu.2]

private theorem sandwich {U : Matrix A A ℂ} (hu : unit U) (X Y : Matrix A A ℂ) :
    (Uᴴ * X * U) * (Uᴴ * Y * U) = Uᴴ * (X * Y) * U := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (Uᴴ * X) U Uᴴ,
    hu.2, mul_one, Matrix.mul_assoc Uᴴ X Y]

private theorem hs_invariant {U : Matrix A A ℂ} (hu : unit U) (X : Matrix A A ℂ) :
    hs (Uᴴ * X * U) = hs X := by
  rw [hs, hs, hs2_trace, hs2_trace, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, ← Matrix.mul_assoc Uᴴ Xᴴ U, sandwich hu, trace_mul_cycle,
    hu.2, one_mul]

private theorem proj_rotate {P R : Op A} (hp : proj P) (hr : unit R) :
    proj (Rᴴ * P * R) := by
  refine ⟨?_, ?_, ?_⟩
  · show (Rᴴ * P * R)ᴴ = _
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hp.1.eq,
      Matrix.mul_assoc]
  · rw [sandwich hr, hp.2.1]
  · rw [trace_mul_cycle, hr.2, one_mul, hp.2.2]

omit [Fintype A] in
private def right (U : Matrix A A ℂ) : Op A := (1 : Matrix A A ℂ) ⊗ₖ U

private theorem right_mul (U V : Matrix A A ℂ) : right (U*V) = right U * right V := by
  rw [right, right, right, ← mul_kronecker_mul, one_mul]

private theorem right_unit {U : Matrix A A ℂ} (hu : unit U) : unit (right U) := by
  simp only [unit, right, conjTranspose_kronecker, conjTranspose_one,
    ← mul_kronecker_mul, one_mul, hu.1, hu.2, one_kronecker_one, and_self]

private theorem right_swap (V : Matrix A A ℂ) :
    swapU V = right V * F A * (right V)ᴴ := by
  have hf (i j : A × A) : (right V * F A) i j = right V i j.swap := by
    simp [Matrix.mul_apply, F]
  ext ⟨a,b⟩ ⟨c,d⟩
  rw [Matrix.mul_apply]
  simp only [hf]
  simp [swapU, right, Matrix.conjTranspose_apply, Matrix.one_apply,
    Fintype.sum_prod_type, apply_ite]

private theorem right_base {U : Matrix A A ℂ} (hu : unit U) :
    right U * p0 A * (right U)ᴴ = orbit U := by
  rw [p0, orbit, mul_smul_comm, smul_mul_assoc, mul_sub, mul_one, sub_mul,
    (right_unit hu).2, right_swap]

private theorem right_orbit {U : Matrix A A ℂ} (hu : unit U) (V : Matrix A A ℂ) :
    right U * orbit V * (right U)ᴴ = orbit (U * V) := by
  rw [orbit, orbit, mul_smul_comm, smul_mul_assoc, mul_sub, mul_one, sub_mul,
    (right_unit hu).2, right_swap, right_swap, right_mul, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

private theorem vsq_q (x : A → ℂ) : vsq x = (SC89.q 1 x).re := by
  rw [SC89.q_dot, one_mulVec]
  simp only [vsq, dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def]
  exact sum_congr rfl fun i _ => by rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]

private theorem vsq_rotate {U : Matrix A A ℂ} (hu : unit U) (x : A → ℂ) :
    vsq (U *ᵥ x) = vsq x := by
  rw [vsq_q, vsq_q, SC89.rotate_q, mul_one, hu.1]

private theorem right_prod (U : Matrix A A ℂ) (x y : A → ℂ) :
    right U *ᵥ (fun i => x i.1 * y i.2) = fun i => x i.1 * (U *ᵥ y) i.2 := by
  funext i
  simp [right, mulVec, dotProduct, Matrix.one_apply, Fintype.sum_prod_type,
    Finset.mul_sum, ite_mul, Finset.sum_ite_irrel]
  exact sum_congr rfl fun j _ => by ring

private theorem excess_rotate {P : Op A} {U : Matrix A A ℂ} {e : ℝ}
    (he : excess P e) (hu : unit U) : excess ((right U)ᴴ * P * right U) e := by
  refine ⟨he.1, ?_⟩
  intro x y hx hy
  rw [prodQ, ← SC89.rotate_q, right_prod]
  exact he.2 x (U *ᵥ y) hx ((vsq_rotate hu y).trans hy)

private theorem distance_rotate {R : Op A} (hr : unit R) (P X : Op A) :
    hs (Rᴴ * P * R - X) = hs (P - R * X * Rᴴ) := by
  rw [← hs_invariant hr (P - R * X * Rᴴ), mul_sub, sub_mul, ← Matrix.mul_assoc Rᴴ,
    ← Matrix.mul_assoc Rᴴ, hr.1, one_mul, Matrix.mul_assoc X, hr.1, mul_one]

end Alignment

open Alignment in
/-- Rotate the second tensor factor so the untwisted antisymmetric projection
is a nearest orbit point, preserving the product-state bound. -/
theorem align {P : Op A} (hp : proj P) {e : ℝ} (he : excess P e) :
    ∃ Q : Op A, proj Q ∧ near Q ∧ excess Q e ∧
      ∃ U : Matrix A A ℂ, unit U ∧ hs (Q - p0 A) = hs (P - orbit U) ∧
      ∀ V : Matrix A A ℂ, unit V → hs (P - orbit U) ≤ hs (P - orbit V) := by
  obtain ⟨U, hu, hmin⟩ := closest P
  have hr := right_unit hu
  have hbase := distance_rotate hr P (p0 A)
  rw [right_base hu] at hbase
  refine ⟨(right U)ᴴ * P * right U, proj_rotate hp hr, ?_, excess_rotate he hu,
    U, hu, hbase, hmin⟩
  intro V hv
  rw [hbase, distance_rotate hr, right_orbit hu]
  exact hmin (U * V) (unit_mul hu hv)

theorem orbit_one (A : Type) [Fintype A] [DecidableEq A] : orbit (1 : Matrix A A ℂ) = p0 A := by
  have s : swapU (1 : Matrix A A ℂ) = F A := by
    ext ⟨i,j⟩ ⟨k,l⟩
    by_cases h : i = l <;> by_cases g : j = k <;> simp [swapU, F, Matrix.one_apply, Ne.symm, *]
  rw [orbit, s]
  rfl
#print axioms align
end SC92
end

