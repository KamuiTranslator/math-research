import QLib92
import Radius89
open Matrix Complex Finset
open scoped ComplexOrder MatrixOrder ComplexConjugate
noncomputable section
namespace SC92
variable {A : Type} [Fintype A] [DecidableEq A]

def hs2 {T : Type} [Fintype T] (M : Matrix T T ℂ) : ℝ := ∑ i, ∑ j, Complex.normSq (M i j)
def hs {T : Type} [Fintype T] (M : Matrix T T ℂ) : ℝ := Real.sqrt (hs2 M)
def vsq (x : A → ℂ) : ℝ := ∑ i, Complex.normSq (x i)
def prodQ (M : Op A) (x y : A → ℂ) : ℝ :=
  (SC89.q M (fun i => x i.1 * y i.2)).re
def F (A : Type) [DecidableEq A] : Op A := Matrix.of fun i j => if i = j.swap then 1 else 0
def orbit (U : Matrix A A ℂ) : Op A := (2:ℂ)⁻¹ • (1 - swapU U)
def p0 (A : Type) [DecidableEq A] : Op A := (2:ℂ)⁻¹ • (1 - F A)
def unit (U : Matrix A A ℂ) : Prop := Uᴴ * U = 1 ∧ U * Uᴴ = 1
def near (P : Op A) : Prop := ∀ U : Matrix A A ℂ, unit U → hs (P - p0 A) ≤ hs (P - orbit U)
def excess (P : Op A) (e : ℝ) : Prop :=
  0 ≤ e ∧ ∀ x y : A → ℂ, vsq x = 1 → vsq y = 1 → 2*prodQ P x y ≤ 1+e
def normal (T : Op A) : Prop :=
  T.IsHermitian ∧ SC89.flipW T = -T ∧ SC89.part (SC89.flipW (T * F A)) = 0
def orthCtl (T : Op A) (b : ℝ) : Prop :=
  ∀ x y : A → ℂ, vsq x = 1 → vsq y = 1 → star x ⬝ᵥ y = 0 → |prodQ T x y| ≤ b
def allCtl (T : Op A) (b : ℝ) : Prop :=
  ∀ x y : A → ℂ, vsq x = 1 → vsq y = 1 → |prodQ T x y| ≤ b
def off (D : Op A) : Op A := (2:ℂ)⁻¹ • (D - SC89.flipW D)
def localBound (A : Type) [Fintype A] [DecidableEq A] (L : ℝ) : Prop :=
  0 ≤ L ∧ ∃ r : ℝ, 0 < r ∧ ∀ P : Op A, proj P → near P → hs (P - p0 A) < r →
      ∀ e : ℝ, excess P e → hs (P - p0 A) ≤ L * e
end SC92
end
