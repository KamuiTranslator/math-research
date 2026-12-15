import SLib92
open Matrix Complex Finset
open scoped ComplexOrder MatrixOrder ComplexConjugate
noncomputable section
namespace SC92
variable {A : Type} [Fintype A] [DecidableEq A]

def δ (i j : A) : ℂ := if i = j then 1 else 0

/-- Coordinate form of complex projective Haar integration through order three. -/
structure Wick (A : Type) [Fintype A] [DecidableEq A] where
  E : ((A → ℂ) → ℂ) →ₗ[ℂ] ℂ
  bounded : ∀ (f : (A → ℂ) → ℂ) (r : ℝ), (∀ x, vsq x = 1 → (f x).re ≤ r) → (E f).re ≤ r
  four : ∀ i j k l : A, (Fintype.card A:ℂ) * ((Fintype.card A:ℂ)+1) *
      E (fun x => conj (x i) * x j * (conj (x k) * x l)) = δ i j * δ k l + δ i l * δ k j
  six : ∀ i j k l s t : A, (Fintype.card A:ℂ) * ((Fintype.card A:ℂ)+1) * ((Fintype.card A:ℂ)+2) *
      E (fun x => conj (x i) * x j * x k * (x l * conj (x s) * conj (x t))) =
        δ i l * δ j s * δ k t + δ i l * δ j t * δ k s +
        δ i j * δ k s * δ l t + δ i j * δ k t * δ l s +
        δ i k * δ j s * δ l t + δ i k * δ j t * δ l s

def normM {T : Type} [Fintype T] (M : Matrix T T ℂ) : ℂ := ∑ i, ∑ j, M i j * conj (M i j)
def normV (v : A → ℂ) : ℂ := ∑ i, v i * conj (v i)
def ptr (T : Op A) : Matrix A A ℂ := SC89.part (SC89.flipW T)
def cubic (T : Op A) (x : A → ℂ) (b : A) : ℂ :=
  ∑ i, ∑ j, ∑ k, conj (x i) * x j * x k * T (i,b) (j,k)
def symIn (M : Op A) : Op A := Matrix.of fun i j => (M i j + M i j.swap) / 2
def cost (M : Op A) (x : A → ℂ) : ℂ := normM (SC89.comp M x) - 2 * normV (SC89.comp M x *ᵥ x)
end SC92
end
