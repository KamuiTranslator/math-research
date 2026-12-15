import QLib92

open Matrix Finset
open scoped MatrixOrder ComplexOrder

noncomputable section
namespace SC92

variable {A : Type} [Fintype A] [DecidableEq A]

/-- The sum of the magnitudes of the negative eigenvalues, with multiplicity. -/
def negativity (W : Op A) (hw : W.IsHermitian) : ℝ :=
  ∑ i, max (0 : ℝ) (-(hw.eigenvalues i))

private theorem spectral_square (W : Op A) (hw : W.IsHermitian) :
    (W * W).trace = ((∑ i, hw.eigenvalues i ^ 2 : ℝ) : ℂ) := by
  let v : A × A → ℂ := RCLike.ofReal ∘ hw.eigenvalues
  let U := hw.eigenvectorUnitary
  calc
    _ = (Unitary.conjStarAlgAut ℂ _ U (diagonal v * diagonal v)).trace := by
      rw [map_mul]
      exact congrArg Matrix.trace (congrArg₂ (· * ·) hw.spectral_theorem hw.spectral_theorem)
    _ = ∑ i, v i * v i := by
      rw [Unitary.conjStarAlgAut_apply, trace_mul_cycle, U.property.1, one_mul,
        diagonal_mul_diagonal, trace_diagonal]
    _ = _ := by
      rw [Complex.ofReal_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [pow_two, Complex.ofReal_mul]
      rfl

/-- Both compression averages are nonnegative. Their marginal terms cancel. -/
theorem bp_purity (W : Op A) (h : bp W) (tr : W.trace = 1) :
    ∑ i, h.1.eigenvalues i ^ 2 ≤ 1 := by
  obtain ⟨p, q⟩ := SC89.bothPSD h.1 h.2
  have a := SC89.avg_nonneg (fun x => SC89.G (SC89.comp W x))
    fun x => (SC89.rankCriterion (p x)).1
  have b := SC89.avg_nonneg (fun y => SC89.G (SC89.comp (SC89.flipW W) y))
    fun y => (SC89.rankCriterion (q y)).1
  have c := add_nonneg a b
  rw [SC89.cancellation, SC89.G, tr, one_mul, spectral_square W h.1] at c
  have d := (Complex.nonneg_iff.mp c).1
  rw [two_mul, Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re] at d
  linarith only [d]

/-- Rigidity excludes equality for an indecomposable operator. -/
theorem strict_purity (rig : rigidity A) (W : Op A) (h : bp W)
    (tr : W.trace = 1) (nd : ¬ decomposable W) :
    ∑ i, h.1.eigenvalues i ^ 2 < 1 := by
  refine lt_of_le_of_ne (bp_purity W h tr) ?_
  intro he
  have eq : W.trace * W.trace = (W * W).trace := by
    rw [tr, spectral_square W h.1, he, Complex.ofReal_one, one_mul]
  apply nd
  rcases rig W h eq with hw | ⟨v, hv⟩
  · refine ⟨W, 0, hw, Matrix.PosSemidef.zero, ?_⟩
    have hz : pt (0 : Op A) = 0 := rfl
    rw [hz, add_zero]
  · exact ⟨0, pure v, Matrix.PosSemidef.zero, posSemidef_vecMulVec_self_star v,
      by rw [zero_add, ← hv]⟩

theorem negativity_trace_norm (W : Op A) (hw : W.IsHermitian) (tr : W.trace = 1) :
    2 * negativity W hw = (∑ i, |hw.eigenvalues i|) - 1 := by
  have te : (∑ i, hw.eigenvalues i) = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_one, ← tr, hw.trace_eq_sum_eigenvalues]
    rfl
  unfold negativity
  rw [← te, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases le_total 0 (hw.eigenvalues i) with hi | hi
  · rw [abs_of_nonneg hi, max_eq_left (neg_nonpos.mpr hi)]
    ring
  · rw [abs_of_nonpos hi, max_eq_right (neg_nonneg.mpr hi)]
    ring

/-- The trace-one hypothesis also excludes the empty index type. -/
theorem twelve (rig : rigidity A) (W : Op A) (h : bp W) (tr : W.trace = 1)
    (nd : ¬ decomposable W) :
    negativity W h.1 < ((Fintype.card A : ℝ) - 1) / 2 := by
  have : Nonempty A := by
    by_contra hn
    have : IsEmpty A := not_nonempty_iff.mp hn
    simp [Matrix.trace] at tr
  have hc : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  have cs : (∑ i, |h.1.eigenvalues i|) ^ 2 ≤
      (Fintype.card A : ℝ) ^ 2 * ∑ i, h.1.eigenvalues i ^ 2 := by
    simpa [Fintype.card_prod, sq_abs, sq (Fintype.card A : ℝ)] using
      sum_mul_sq_le_sq_mul_sq (univ : Finset (A × A)) (fun _ => (1 : ℝ))
        (fun i => |h.1.eigenvalues i|)
  have bound : (∑ i, |h.1.eigenvalues i|) ^ 2 < (Fintype.card A : ℝ) ^ 2 := by
    exact cs.trans_lt (mul_lt_of_lt_one_right (pow_pos hc 2) (strict_purity rig W h tr nd))
  have lt : (∑ i, |h.1.eigenvalues i|) < (Fintype.card A : ℝ) := by
    by_contra! hn
    exact bound.not_ge (pow_le_pow_left₀ hc.le hn 2)
  linarith only [lt, negativity_trace_norm W h.1 tr]

#print axioms twelve
end SC92
end
