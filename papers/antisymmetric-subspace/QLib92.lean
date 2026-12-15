import Reflect89
open Matrix
open scoped MatrixOrder ComplexOrder ComplexConjugate
noncomputable section
namespace SC92
variable {A : Type} [Fintype A] [DecidableEq A]
abbrev Op (A : Type) := Matrix (A × A) (A × A) ℂ
def pt (W : Op A) : Op A := Matrix.of fun i j => W (j.1,i.2) (i.1,j.2)
def bp (W : Op A) : Prop :=
  W.IsHermitian ∧ ∀ (x y : A → ℂ), 0 ≤ SC89.q W (fun i => x i.1 * y i.2)
def pure (v : A × A → ℂ) : Op A := vecMulVec v (star v)
def decomposable (W : Op A) : Prop :=
  ∃ X Y : Op A, X.PosSemidef ∧ Y.PosSemidef ∧ W = X + pt Y
def rigidity (A : Type) [Fintype A] [DecidableEq A] : Prop :=
  ∀ W : Op A, bp W → W.trace * W.trace = (W*W).trace →
    W.PosSemidef ∨ ∃ v : A × A → ℂ, W = pt (pure v)
def swapU (U : Matrix A A ℂ) : Op A := Matrix.of fun i j => U i.2 j.1 * conj (U j.2 i.1)
def anti (P : Op A) : Prop :=
  ∃ U : Matrix A A ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ (1 : Op A) - (2 : ℂ) • P = swapU U
def prodBound (P : Op A) : Prop :=
   ∀ x y : A → ℂ, 2 * SC89.q P (fun i => x i.1 * y i.2) ≤
    SC89.q 1 (fun i : A × A => x i.1 * y i.2)
def proj (P : Op A) : Prop :=
   P.IsHermitian ∧ P*P=P ∧ 2*P.trace = (Fintype.card A : ℂ)^2 - (Fintype.card A : ℂ)
end SC92
end
