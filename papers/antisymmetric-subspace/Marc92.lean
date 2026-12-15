import QLib92

open Matrix Finset
open scoped MatrixOrder ComplexOrder ComplexConjugate

noncomputable section
namespace SC92

set_option maxHeartbeats 1800000

/-- Marciniak, arXiv:0812.2311v3, Theorem 2.2 (p. 9), specialized
to equal finite dimensions. The vector test includes all one-dimensional
orthogonal projections, and their nonnegative multiples by linearity. -/
def Marciniak (A : Type) [Fintype A] [DecidableEq A] : Prop :=
  ∀ Φ : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ,
    (∀ X, X.PosSemidef → (Φ X).PosSemidef) →
    (∀ z : A → ℂ, (Φ (vecMulVec z (star z))).rank ≤ 1) →
    (∃ (ω : Matrix A A ℂ →ₗ[ℂ] ℂ) (Q : Matrix A A ℂ),
        (∀ X, X.PosSemidef → 0 ≤ ω X) ∧ Q.IsHermitian ∧ Q * Q = Q ∧
        Q.rank = 1 ∧ ∀ X, Φ X = ω X • Q) ∨
    (∃ B : Matrix A A ℂ, ∀ X, Φ X = B * X * Bᴴ) ∨
    (∃ C : Matrix A A ℂ, ∀ X, Φ X = C * Xᵀ * Cᴴ)

variable {A : Type} [Fintype A] [DecidableEq A]

/-- The complex-linear map with Choi matrix W. -/
def blockMap (W : Op A) : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ where
  toFun X := Matrix.of fun s t => ∑ i, ∑ j, X i j * W (i,s) (j,t)
  map_add' X Y := by
    ext s t
    simp only [Matrix.of_apply, Matrix.add_apply, add_mul, sum_add_distrib]
  map_smul' c X := by
    ext s t
    simp only [Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply, smul_eq_mul,
      mul_assoc, mul_sum]

private def E (i j : A) : Matrix A A ℂ :=
  Matrix.of fun a b => if j = b then (if i = a then 1 else 0) else 0

omit [DecidableEq A] in
theorem blockMap_pure (W : Op A) (z : A → ℂ) :
    blockMap W (vecMulVec z (star z)) = SC89.comp W (star z) := by
  ext s t
  simp [blockMap, SC89.comp, SC89.sl, SC89.q, vecMulVec]

private theorem blockMap_unit (W : Op A) (i j s t : A) :
    blockMap W (E i j) s t = W (i,s) (j,t) := by
  simp [blockMap, E, ite_mul]

/-- Positivity on all matrices in the positive cone follows by expanding a
Gram matrix as a sum of outer products of conjugated rows. -/
theorem blockMap_positive {W : Op A} (p : ∀ x, (SC89.comp W x).PosSemidef)
    (X : Matrix A A ℂ) (hx : X.PosSemidef) : (blockMap W X).PosSemidef := by
  obtain ⟨K, hk⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx.nonneg
  have gram : X = ∑ i, vecMulVec (star (K i)) (star (star (K i))) := by
    rw [hk]
    ext s t
    simp [Matrix.sum_apply, Matrix.mul_apply, vecMulVec]
  rw [gram, map_sum, ← Matrix.nonneg_iff_posSemidef]
  refine sum_nonneg fun i _ => ?_
  rw [blockMap_pure]
  exact (p _).nonneg

private theorem functional_units (ω : Matrix A A ℂ →ₗ[ℂ] ℂ) (X : Matrix A A ℂ) :
    ω X = ∑ i, ∑ j, X i j * ω (E i j) := by
  have h : X = ∑ i, ∑ j, X i j • E i j := by
    ext s t
    simp [Matrix.sum_apply, E, mul_ite]
  calc
    _ = ω (∑ i, ∑ j, X i j • E i j) := congrArg ω h
    _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]

/-- For a functional times a fixed projection, contraction against a vector
reshaped to Y gives ω(Yᴴ Q Y), hence the Choi matrix is positive. -/
private theorem functional_positive {W : Op A} (hw : W.IsHermitian)
    (ω : Matrix A A ℂ →ₗ[ℂ] ℂ) (Q : Matrix A A ℂ)
    (hω : ∀ X, X.PosSemidef → 0 ≤ ω X) (hq : Q.IsHermitian) (hqq : Q * Q = Q)
    (hf : ∀ X, blockMap W X = ω X • Q) : W.PosSemidef := by
  have qp : Q.PosSemidef := by
    simpa only [hq.eq, hqq] using posSemidef_conjTranspose_mul_self Q
  have entry (i j s t : A) : W (i,s) (j,t) = ω (E i j) * Q s t := by
    rw [← blockMap_unit W i j s t, hf, Matrix.smul_apply, smul_eq_mul]
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hw
  intro z
  let Y : Matrix A A ℂ := Matrix.of fun s i => z (i,s)
  rw [← SC89.q_dot]
  apply le_of_le_of_eq (hω _ (qp.conjTranspose_mul_mul_same Y))
  rw [functional_units, Matrix.mul_assoc]
  simp only [SC89.q, Fintype.sum_prod_type, entry, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.star_def, Y, Matrix.of_apply, mul_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private theorem congruence_entry (B : Matrix A A ℂ) (i j s t : A) :
    (B * E i j * Bᴴ) s t = B s i * conj (B t j) := by
  simp [Matrix.mul_apply, E, mul_ite, ite_mul]

omit [Fintype A] in
private theorem transpose_unit (i j : A) : (E i j)ᵀ = E j i := by
  ext a b
  simp only [Matrix.transpose_apply, E, Matrix.of_apply]
  split_ifs <;> rfl

/-- The only classification input is Marciniak's three alternatives. -/
theorem rigidity_of_marc (m : Marciniak A) : rigidity A := by
  intro W hp he
  obtain ⟨pa, pb⟩ := SC89.bothPSD hp.1 hp.2
  have rank_test (z : A → ℂ) : (blockMap W (vecMulVec z (star z))).rank ≤ 1 := by
    rw [blockMap_pure]
    exact (SC89.uniform_both W pa pb he).1 _
  rcases m (blockMap W) (blockMap_positive pa) rank_test with
    ⟨ω, Q, hω, hq, hqq, _, hf⟩ | ⟨B, hb⟩ | ⟨C, hc⟩
  · exact Or.inl (functional_positive hp.1 ω Q hω hq hqq hf)
  · left
    let v : A × A → ℂ := fun i => B i.2 i.1
    have hw : W = pure v := by
      ext ⟨i,s⟩ ⟨j,t⟩
      rw [← blockMap_unit W i j s t, hb, congruence_entry]
      rfl
    rw [hw]
    exact posSemidef_vecMulVec_self_star v
  · refine Or.inr ⟨fun i => C i.2 i.1, ?_⟩
    ext ⟨i,s⟩ ⟨j,t⟩
    rw [← blockMap_unit W i j s t, hc, transpose_unit, congruence_entry]
    rfl

#print axioms rigidity_of_marc
end SC92
end
