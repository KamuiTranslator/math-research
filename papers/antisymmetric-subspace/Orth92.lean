import Wick92

open Matrix Finset
open scoped ComplexConjugate ComplexOrder
noncomputable section
namespace SC92
variable {A : Type} [Fintype A] [DecidableEq A]

omit [DecidableEq A] in
private lemma dot_vsq (x : A → ℂ) : star x ⬝ᵥ x = (vsq x : ℂ) := by
  simp only [vsq, Complex.ofReal_sum, dotProduct, Pi.star_apply, Complex.star_def]
  exact sum_congr rfl fun i _ => by rw [mul_comm, Complex.mul_conj]

private lemma orth_spectral_norm (N : Matrix A A ℂ) (hn : N.IsHermitian) :
    (normM N).re = ∑ i, hn.eigenvalues i ^ 2 := by
  let v : A → ℂ := RCLike.ofReal ∘ hn.eigenvalues
  let U := hn.eigenvectorUnitary
  have htr : normM N = (N * N).trace := by
    have e : normM N = (N * Nᴴ).trace := by
      simp only [normM, Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply,
        Complex.star_def]
    rwa [hn.eq] at e
  suffices normM N = ((∑ i, hn.eigenvalues i ^ 2 : ℝ) : ℂ) by
    rw [this, Complex.ofReal_re]
  calc
    _ = (N * N).trace := htr
    _ = (Unitary.conjStarAlgAut ℂ _ U (diagonal v * diagonal v)).trace := by
      rw [map_mul]
      exact congrArg Matrix.trace (congrArg₂ (· * ·) hn.spectral_theorem hn.spectral_theorem)
    _ = ∑ i, v i * v i := by
      rw [Unitary.conjStarAlgAut_apply, trace_mul_cycle, U.property.1, one_mul,
        diagonal_mul_diagonal, trace_diagonal]
    _ = _ := by
      rw [Complex.ofReal_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [pow_two, Complex.ofReal_mul]
      rfl

private lemma orth_basis_vsq {N : Matrix A A ℂ} (hn : N.IsHermitian) (i : A) :
    vsq (hn.eigenvectorBasis i).ofLp = 1 := by
  let U : Matrix A A ℂ := hn.eigenvectorUnitary
  let e : A → ℂ := Pi.single i 1
  have he : U *ᵥ e = (hn.eigenvectorBasis i).ofLp := hn.eigenvectorUnitary_mulVec i
  have hu : Uᴴ * U = 1 := hn.eigenvectorUnitary.property.1
  apply Complex.ofReal_injective
  rw [Complex.ofReal_one, ← dot_vsq, ← he]
  have rot := SC89.rotate_q 1 U e
  rw [mul_one, hu, SC89.q_dot, SC89.q_dot, one_mulVec, one_mulVec] at rot
  rw [rot]
  simp [e, dotProduct, Pi.single_apply]

/-- Every nonzero eigenmode of the two-sided compression lies in the
orthogonal complement of x, so the orthogonal product bound applies to it. -/
theorem orth_bound {M : Op A} (h : normal M) {b : ℝ} (hb : 0 ≤ b)
    (ho : orthCtl M b) (x : A → ℂ) (hx : vsq x = 1) :
    (normM ((1 - vecMulVec x (star x)) * SC89.comp M x *
      (1 - vecMulVec x (star x)))).re ≤ (Fintype.card A : ℝ) * b^2 := by
  let Q := 1 - vecMulVec x (star x)
  let N := Q * SC89.comp M x * Q
  have hq : Q.IsHermitian :=
    Matrix.PosSemidef.one.isHermitian.sub (posSemidef_vecMulVec_self_star x).isHermitian
  have hn : N.IsHermitian := by
    change (Q * SC89.comp M x * Q)ᴴ = _
    rw [conjTranspose_mul, conjTranspose_mul, hq.eq, (SC89.compHerm h.1 x).eq, ← mul_assoc]
  have qx : Q *ᵥ x = 0 := by
    unfold Q
    rw [sub_mulVec, one_mulVec, vecMulVec_mulVec, dot_vsq, hx, Complex.ofReal_one]
    ext j
    simp
  have nx : N *ᵥ x = 0 := by
    unfold N
    rw [← mulVec_mulVec, qx, mulVec_zero]
  have eig (i : A) : |hn.eigenvalues i| ≤ b := by
    by_cases hz : hn.eigenvalues i = 0
    · rwa [hz, abs_zero]
    let y := (hn.eigenvectorBasis i).ofLp
    let r : ℂ := hn.eigenvalues i
    have hyr : N *ᵥ y = r • y := by
      simpa [r, y, Complex.real_smul] using hn.mulVec_eigenvectorBasis i
    have hy : vsq y = 1 := orth_basis_vsq hn i
    have hxy : star x ⬝ᵥ y = 0 := by
      have hr : r ≠ 0 := by simpa [r] using hz
      have he : r * (star x ⬝ᵥ y) = 0 := by
        rw [← smul_eq_mul, ← dotProduct_smul, ← hyr, dotProduct_mulVec,
          ← hn.eq, ← star_mulVec, nx, star_zero, zero_dotProduct]
      exact (mul_eq_zero.mp he).resolve_left hr
    have qy : Q *ᵥ y = y := by
      unfold Q
      rw [sub_mulVec, one_mulVec, vecMulVec_mulVec, hxy]
      ext j
      simp
    have eq : SC89.q (SC89.comp M x) y = SC89.q N y := by
      have he := SC89.rotate_q (SC89.comp M x) Q y
      rw [qy, hq.eq] at he
      exact he
    have he := ho x y hx hy hxy
    rw [prodQ, SC89.pairEval, eq, SC89.q_dot, hyr, dotProduct_smul, dot_vsq,
      hy, Complex.ofReal_one, smul_eq_mul, mul_one] at he
    exact he
  change (normM N).re ≤ _
  rw [orth_spectral_norm N hn]
  calc
    _ ≤ ∑ _i : A, b^2 := sum_le_sum fun i _ => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (eig i) 2
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

#print axioms orth_bound
end SC92
end
