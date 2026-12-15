import Base93

open Finset
noncomputable section
namespace W93
variable {A I D : Type} [DecidableEq D] [Fintype I] (x : A → Word I D)

theorem kernel_diag (p : Pair A I D) : kernel x p p = weight (label x p) := by
  calc
    _ = ∏ k, (if label x p k ≠ none then (2 : ℝ) else 1) := by
      apply Finset.prod_congr rfl
      intro k _
      by_cases h : x p.1 k = p.2 k <;> norm_num [localEntry, label, h]
    _ = _ := by rw [← Finset.prod_filter, Finset.prod_const]; rfl

theorem kernel_zero {p q : Pair A I D} (h : label x p ≠ label x q) :
    kernel x p q = 0 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp h
  unfold kernel
  apply Finset.prod_eq_zero (Finset.mem_univ k)
  have h₁ : ¬ (x p.1 k = x q.1 k ∧ p.2 k = q.2 k) := by
    intro s
    exact hk (by simp only [label, s.1, s.2])
  have h₂ : ¬ (x p.1 k = p.2 k ∧ x q.1 k = q.2 k) := by
    intro s
    exact hk (by simp only [label, s.1, s.2, ite_true])
  rw [localEntry, ite_eq_right h₁, ite_eq_right h₂, sub_zero]

private theorem local_abs (a b c d : D)
    (h : (if a = b then none else some (a,b)) = (if c = d then none else some (c,d))) :
    |localEntry a b c d| = localEntry a b a b := by
  by_cases ab : a = b <;> by_cases cd : c = d
  · subst b
    subst d
    by_cases ac : a = c <;> norm_num [localEntry, ac]
  · simp [ab, cd] at h
  · simp [ab, cd] at h
  · simp [ab, cd] at h
    obtain ⟨rfl, rfl⟩ := h
    norm_num [localEntry, ab]

theorem kernel_abs {p q : Pair A I D} (h : label x p = label x q) :
    |kernel x p q| = weight (label x p) := by
  rw [← kernel_diag x p, kernel, kernel, Finset.abs_prod]
  exact Finset.prod_congr rfl fun k _ => local_abs _ _ _ _ (congrFun h k)

#print axioms kernel_diag
#print axioms kernel_zero
#print axioms kernel_abs
end W93
end
