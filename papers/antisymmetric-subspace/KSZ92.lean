import SLib92
open Matrix Complex Finset
open scoped ComplexOrder MatrixOrder ComplexConjugate
noncomputable section
namespace SC92
def form4 {A : Type} [Fintype A] (X : Op A) (a b c d : A → ℂ) : ℂ :=
  ∑ i : A × A, ∑ j : A × A, a i.1 * b i.2 * c j.1 * d j.2 * X i j

/-- Multilinear Kahane–Salem–Zygmund inequality, four Hilbert factors. -/
def KSZ (C : ℝ) : Prop := ∀ m : ℕ, 1 ≤ m →
  ∃ X : Op (Fin m), (∀ i j, Complex.normSq (X i j) = 1) ∧
  ∀ a b c d : Fin m → ℂ, vsq a ≤ 1 → vsq b ≤ 1 → vsq c ≤ 1 → vsq d ≤ 1 →
    ‖form4 X a b c d‖ ≤ C * Real.sqrt (m:ℝ)
variable {A : Type} [Fintype A] [DecidableEq A]
def mask (X : Op A) (I J K L : Finset A) : Op A := Matrix.of fun i j =>
  if i.1 ∈ I ∧ i.2 ∈ J ∧ j.1 ∈ K ∧ j.2 ∈ L then X i j else 0
def diff (Y : Op A) : Op A := Y + Yᴴ - SC89.flipW Y - SC89.flipW Yᴴ
end SC92
end
