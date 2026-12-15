import Mathlib.Analysis.Matrix.Order
open Matrix Finset
noncomputable section
namespace W93

abbrev Word (I D : Type) := I → D
abbrev Pair (A I D : Type) := A × Word I D
abbrev Tag (I D : Type) := I → Option (D × D)

variable {A I D : Type} [DecidableEq D]

def label (x : A → Word I D) (p : Pair A I D) : Tag I D :=
  fun k => if x p.1 k = p.2 k then none else some (x p.1 k, p.2 k)

def cross (p q : Pair A I D) : Pair A I D := (p.1,q.2)

def active (x : A → Word I D) (l : Tag I D) : Prop :=
  ∃ p q, label x p = l ∧ label x q = l ∧ p ≠ q

def good (x : A → Word I D) (p q : Pair A I D) : Prop :=
  label x p = label x q ∧ active x (label x p)

def separated (x : A → Word I D) : Prop :=
  Function.Injective x ∧ ∀ i j k : A, i ≠ j → i ≠ k → j ≠ k →
    ∃ a, x i a ≠ x j a ∧ x i a ≠ x k a ∧ x j a ≠ x k a

def weight [Fintype I] (l : Tag I D) : ℝ :=
  (2:ℝ)^((univ.filter fun i => l i ≠ none).card)

def localEntry (a b c d : D) : ℝ :=
  (if a = c ∧ b = d then 2 else 0) - (if a = b ∧ c = d then 1 else 0)

def kernel [Fintype I] (x : A → Word I D) (p q : Pair A I D) : ℝ :=
  ∏ k, localEntry (x p.1 k) (p.2 k) (x q.1 k) (q.2 k)

end W93
end
