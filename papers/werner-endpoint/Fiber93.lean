import Mathlib.Analysis.Matrix.Order
open Matrix Finset
namespace W93

/-- Apply the rank-two diagonal bound independently to each label.
    Repeated rows or columns are permitted in the submatrix. -/
theorem fiberBound {A B L : Type} [Fintype A] [Fintype B] [Fintype L] [DecidableEq L]
    (C : Matrix A B ℂ) (h : C.rank ≤ 2) (lab : A × B → L) (w : L → ℝ)
    (hw : ∀ l, 0 ≤ w l)
    (diagHyp : ∀ (T : Type) [Fintype T] [DecidableEq T] (D : Matrix T T ℂ),
      D.rank ≤ 2 → (∑ i, ‖D i i‖)^2 ≤ 2 * (∑ i, ∑ j, ‖D i j‖^2)) :
    0 ≤ ∑ p : A × B, ∑ q : A × B, if lab p = lab q then w (lab p) *
      (2*‖C p.1 q.2‖^2 - ‖C p.1 p.2‖*‖C q.1 q.2‖) else 0 := by
  classical
  rw [← Fintype.sum_fiberwise lab]
  refine sum_nonneg fun l _ => ?_
  let T := {p : A × B // lab p = l}
  let D : Matrix T T ℂ := C.submatrix (fun p : T => p.val.1) (fun q : T => q.val.2)
  have hd : D.rank ≤ 2 := (C.rank_submatrix_le _ _).trans h
  calc
    0 ≤ w l * (2 * (∑ i, ∑ j, ‖D i j‖^2) - (∑ i, ‖D i i‖)^2) :=
      mul_nonneg (hw l) (sub_nonneg.mpr (diagHyp T D hd))
    _ = ∑ i : T, ∑ j : T, w l * (2*‖D i j‖^2 - ‖D i i‖*‖D j j‖) := by
      rw [pow_two (∑ i, ‖D i i‖), Finset.sum_mul_sum]
      simp only [Finset.mul_sum, Finset.sum_sub_distrib, mul_sub]
    _ = _ := by
      refine sum_congr rfl fun p _ => ?_
      simp only [p.property]
      rw [← Finset.sum_filter, Finset.sum_subtype (p := fun q => lab q = l)
        _ (fun q => by simp [eq_comm])]
      rfl

#print axioms fiberBound
end W93
