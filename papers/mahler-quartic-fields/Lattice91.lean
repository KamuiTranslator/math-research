import LemmaTwo91
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

noncomputable section
namespace LemmaTwo91
open Module
variable {K : Type} [Field K] [Algebra ℚ K] {p : Params} {disc : ℕ}

theorem determinant_rule (K : Type) [Field K] [Algebra ℚ K] : LatticeRule K :=
  fun b h H => AddSubgroup.relIndex_eq_abs_det (lattice b) (lattice h) H b h rfl rfl

theorem lemma2 [CharZero K] (s : PPW p K disc) :
    CyclicQuartic K ∧
    (p.imag = false → ∀ φ : K →ₐ[ℚ] ℂ, ∀ x, (φ x).im = 0) ∧
    (p.imag = true → ¬ Nonempty (K →ₐ[ℚ] ℝ)) ∧
    finrank ℚ (IntermediateField.adjoin ℚ ({s.b 1} : Set K)) = 2 ∧
    (∀ L : IntermediateField ℚ K, finrank ℚ L = 2 →
      L = IntermediateField.adjoin ℚ ({s.b 1} : Set K)) ∧
    (∀ z : K, IsIntegral ℤ z → 4*z ∈ lattice s.b) ∧
    (∀ z : K, z ∈ lattice s.b → IsIntegral ℤ z) ∧
    let I := (lattice s.b).relIndex (ringInts K)
    I = count p.kind ∧ (∃ e : ℕ, I = 2^e) ∧ I ≤ 16 ∧ I ≤ 256 ∧
    (disc:ℝ) = 256 * (p.q:ℝ)^2 * (p.D:ℝ)^3 / (I:ℝ)^2 ∧
    (p.q:ℝ)^2 * (p.D:ℝ)^3 ≤ disc ∧
    (disc:ℝ) ≤ 256 * (p.q:ℝ)^2 * (p.D:ℝ)^3 :=
  lemmaTwo s (determinant_rule K)

#print axioms determinant_rule
#print axioms lemma2
#check lemma2
end LemmaTwo91
end
