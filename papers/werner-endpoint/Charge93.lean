import Mathlib.Analysis.Matrix.Order

namespace W93
open Finset

theorem charge {P : Type} [Fintype P] [DecidableEq P]
    (good : P → P → Prop) [DecidableRel good] (cross : P → P → P)
    (f : P → ℝ) (g : P → P → ℝ) (s : P → P → ℝ)
    (hf : ∀ p, 0 ≤ f p)
    (hinj : ∀ p q r t, good p q → good r t → cross p q = cross r t → p = r ∧ q = t)
    (hb : ∀ p q, s p q ≤ g p q + if good p q then f (cross p q) else 0)
    (hs : 0 ≤ ∑ p, ∑ q, s p q) :
    0 ≤ (∑ p, f p) + ∑ p, ∑ q, g p q := by
  let D : Finset (P × P) := univ.filter fun a => good a.1 a.2
  let C : P × P → P := fun a => cross a.1 a.2
  have hi : Set.InjOn C (↑D : Set (P × P)) := by
    intro a ha b hb' e
    obtain ⟨h₁,h₂⟩ := hinj a.1 a.2 b.1 b.2
      (mem_filter.mp ha).2 (mem_filter.mp hb').2 e
    exact Prod.ext h₁ h₂
  have hcost : (∑ p, ∑ q, if good p q then f (cross p q) else 0) ≤ ∑ p, f p := by
    calc
      _ = ∑ a ∈ D, f (C a) := by simp only [D, C, sum_filter, Fintype.sum_prod_type]
      _ = ∑ p ∈ D.image C, f p := (sum_image hi).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun p _ _ => hf p)
  have h := hs.trans (sum_le_sum fun p _ => sum_le_sum fun q _ => hb p q)
  simp only [sum_add_distrib] at h
  rw [add_comm]
  exact h.trans (add_le_add le_rfl hcost)

#print axioms charge
end W93
