import Endpoint93
open Finset Matrix
noncomputable section
namespace W93
variable {A I D : Type} [DecidableEq D]

def frame (x : A → Word I D) : Prop :=
  Function.Injective x ∧ ∀ i j k : A, i ≠ j → i ≠ k → j ≠ k →
    ∃ a, x i a ≠ x j a ∧ x i a ≠ x k a

def within (x : A → Word I D) (i : A) (y : Word I D) (j : A) : Prop :=
  i ≠ j ∧ ∀ a, x j a = x i a ∨ x j a = y a

variable [Fintype I]
def distW (u v : Word I D) : ℕ := (univ.filter fun a => u a ≠ v a).card

open Classical in
def share (x : A → Word I D) (i : A) (y : Word I D) (j : A) : ℝ :=
  if within x i y j then 2 / (2:ℝ)^distW (x i) (x j) else 0

def capacity [Fintype A] (x : A → Word I D) : Prop :=
  ∀ i y, ∑ j, share x i y j ≤ 1

end W93
end
