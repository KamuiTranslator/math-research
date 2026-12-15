import QLib92
open Matrix Finset Complex
open scoped MatrixOrder ComplexOrder ComplexConjugate
noncomputable section
namespace SC92
set_option maxHeartbeats 1800000

variable {A : Type} [Fintype A] [DecidableEq A]

omit [DecidableEq A] in
private theorem swapSquareEntry (U : Matrix A A ℂ) (a b c d : A) :
    (swapU U * swapU U) (a,b) (c,d) = (U * Uᴴ) b d * (Uᴴ * U) a c := by
  simp only [Matrix.mul_apply, swapU, Matrix.of_apply, Fintype.sum_prod_type,
    Matrix.conjTranspose_apply, Complex.star_def, Finset.sum_mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [DecidableEq A] in
private theorem swapTrace (U : Matrix A A ℂ) :
    (swapU U).trace = (Uᴴ * U).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, swapU, Matrix.of_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

private theorem swapUnitary (U : Matrix A A ℂ) (hm : 2 ≤ Fintype.card A)
    (sq : swapU U * swapU U = 1) (tr : (swapU U).trace = (Fintype.card A : ℂ)) :
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
  have hn : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have tl : (Uᴴ * U).trace = (Fintype.card A : ℂ) := (swapTrace U).symm.trans tr
  have tr' : (U * Uᴴ).trace = (Fintype.card A : ℂ) := (trace_mul_comm U Uᴴ).trans tl
  constructor
  · ext i j
    apply mul_left_cancel₀ hn
    calc
      _ = (U * Uᴴ).trace * (Uᴴ * U) i j := by rw [tr']
      _ = ∑ k : A, (swapU U * swapU U) (i,k) (j,k) := by
        simp only [Matrix.trace, Matrix.diag_apply, sum_mul, swapSquareEntry]
      _ = _ := by simp [sq, Matrix.one_apply]
  · ext i j
    apply mul_right_cancel₀ hn
    calc
      _ = (U * Uᴴ) i j * (Uᴴ * U).trace := by rw [tl]
      _ = ∑ k : A, (swapU U * swapU U) (k,i) (k,j) := by
        simp only [Matrix.trace, Matrix.diag_apply, mul_sum, swapSquareEntry]
      _ = _ := by simp [sq, Matrix.one_apply, mul_comm]

theorem thirteen (hm : 2 ≤ Fintype.card A) (rig : rigidity A) {P : Op A}
    (hp : proj P) (h : prodBound P) : anti P := by
  obtain ⟨ph, pp, tp⟩ := hp
  let W : Op A := 1 - (2:ℂ) • P
  have wb : bp W := by
    constructor
    · change (1 - (2:ℂ) • P)ᴴ = _
      simp [W, ph.eq]
    · intro x y
      have qlin (v : A × A → ℂ) : SC89.q W v = SC89.q 1 v - 2 * SC89.q P v := by
        simp only [W, SC89.q, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_sub,
          sum_sub_distrib, mul_sum]
        congr 1
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      rw [qlin]
      exact sub_nonneg.mpr (h x y)
  have sq : W * W = 1 := by
    simp only [W, two_smul, mul_sub, sub_mul, mul_add, add_mul, pp, one_mul, mul_one]
    abel
  have tr : W.trace = (Fintype.card A : ℂ) := by
    simp only [W, trace_sub, trace_one, Fintype.card_prod, trace_smul, smul_eq_mul, tp,
      Nat.cast_mul]
    ring
  rcases rig W wb (by simp [tr, sq, Fintype.card_prod]) with pos | ⟨v, hv⟩
  · have neg := (pos.mul_mul_conjTranspose_same P).trace_nonneg
    have sandwich : P * W * Pᴴ = -P := by
      simp only [W, ph.eq, two_smul, mul_sub, sub_mul, mul_add, add_mul, pp, one_mul, mul_one]
      abel
    rw [sandwich, trace_neg] at neg
    have nonpos : 2 * P.trace ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by norm_num) (neg_nonneg.mp neg)
    rw [tp] at nonpos
    have r := Complex.re_le_re nonpos
    simp [pow_two] at r
    have hm' : (2:ℝ) ≤ (Fintype.card A : ℝ) := by exact_mod_cast hm
    exfalso
    nlinarith
  · let U : Matrix A A ℂ := Matrix.of fun i j => v (j,i)
    have hu : W = swapU U := by
      rw [hv]
      rfl
    rw [hu] at sq tr
    obtain ⟨hl, hr⟩ := swapUnitary U hm sq tr
    exact ⟨U, hl, hr, hu⟩

#print axioms thirteen
end SC92
end
