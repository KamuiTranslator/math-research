import Mathlib.Analysis.Matrix.Order

open Matrix Finset
namespace W93

theorem diagBound {A : Type} [Fintype A] [DecidableEq A] (B : Matrix A A ℂ)
    (h : B.rank ≤ 2) :
    (∑ i, ‖B i i‖)^2 ≤ 2 * (∑ i, ∑ j, ‖B i j‖^2) := by
  classical
  let E := EuclideanSpace ℂ A
  let e : (A → ℂ) ≃ₗ[ℂ] E := (WithLp.linearEquiv 2 ℂ (A → ℂ)).symm
  let V := Submodule.span ℂ (Set.range B.col)
  let W := V.map e.toLinearMap
  let v (i : A) : W := ⟨e (B.col i), ⟨B.col i,
    Submodule.subset_span (Set.mem_range_self i), rfl⟩⟩
  let b := stdOrthonormalBasis ℂ W
  let r := Module.finrank ℂ W
  let f (p : A × Fin r) : ℝ := ‖(b.repr (v p.1)) p.2‖
  let g (p : A × Fin r) : ℝ := ‖(b p.2 : E) p.1‖
  have hr : r ≤ 2 := by
    calc
      r = Module.finrank ℂ V := (V.equivMapOfInjective e.toLinearMap e.injective).finrank_eq.symm
      _ = B.rank := B.rank_eq_finrank_span_cols.symm
      _ ≤ 2 := h
  have hd (i : A) : ‖B i i‖ ≤ ∑ t : Fin r, f (i,t) * g (i,t) := by
    let ev : W →ₗ[ℂ] ℂ := (LinearMap.proj i).comp (e.symm.toLinearMap.comp W.subtype)
    have hz := congrArg ev (b.sum_repr (v i))
    rw [map_sum] at hz
    simp only [map_smul, smul_eq_mul] at hz
    change (∑ t : Fin r, b.repr (v i) t * (b t : E) i) = B i i at hz
    rw [← hz]
    simpa [f, g, norm_mul] using
      (norm_sum_le (univ : Finset (Fin r)) (fun t => b.repr (v i) t * (b t : E) i))
  have hf : (∑ p, f p ^ 2) = ∑ i, ∑ j, ‖B i j‖ ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm (f := fun i j => ‖B i j‖ ^ 2)]
    apply sum_congr rfl
    intro i _
    change (∑ t, ‖b.repr (v i) t‖^2) = ∑ j, ‖B j i‖^2
    rw [← EuclideanSpace.norm_sq_eq, b.repr.norm_map]
    exact EuclideanSpace.norm_sq_eq (v i : E)
  have hg : (∑ p, g p ^ 2) = (r : ℝ) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    calc
      _ = ∑ _t : Fin r, (1 : ℝ) := by
        apply sum_congr rfl
        intro t _
        change (∑ i, ‖(b t : E) i‖^2) = 1
        rw [← EuclideanSpace.norm_sq_eq]
        change ‖b t‖ ^ 2 = 1
        rw [b.orthonormal.norm_eq_one t, one_pow]
      _ = _ := by simp
  have hd' : (∑ i, ‖B i i‖) ≤ ∑ p, f p * g p := by
    rw [Fintype.sum_prod_type]
    exact sum_le_sum fun i _ => hd i
  calc
    _ ≤ (∑ p, f p * g p) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity) hd'
    _ ≤ (∑ p, f p ^ 2) * ∑ p, g p ^ 2 := sum_mul_sq_le_sq_mul_sq univ f g
    _ = (∑ i, ∑ j, ‖B i j‖ ^ 2) * (r : ℝ) := by rw [hf, hg]
    _ ≤ _ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (by positivity)

#print axioms diagBound
end W93
