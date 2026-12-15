import QLib92
open Matrix Finset
open scoped MatrixOrder ComplexOrder ComplexConjugate
noncomputable section
namespace SC92
variable {A : Type} [Fintype A] [DecidableEq A] {P : Op A}

/-- Homogeneous squared overlap with every product vector, for each vector
    in the fixed space. All vector lengths are Euclidean. -/
def schmidtBound (P : Op A) : Prop :=
  ∀ z : A × A → ℂ, P *ᵥ z = z → ∀ x y : A → ℂ,
    let v : A × A → ℂ := fun i => x i.1 * y i.2
    2 * ‖star v ⬝ᵥ z‖ ^ 2 ≤ (∑ i, ‖z i‖ ^ 2) * (∑ i, ‖v i‖ ^ 2)

private lemma sqLength (v : A × A → ℂ) :
    SC89.q 1 v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
  rw [SC89.q_dot, one_mulVec, Complex.ofReal_sum]
  exact sum_congr rfl fun i _ => by
    rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem prodBound_of_schmidt (hP : proj P) (hs : schmidtBound P) : prodBound P := by
  intro x y
  let v : A × A → ℂ := fun i => x i.1 * y i.2
  let z := P *ᵥ v
  have hz : P *ᵥ z = z := by unfold z; rw [mulVec_mulVec, hP.2.1]
  have hq : SC89.q P v = SC89.q 1 z := by
    unfold z
    rw [SC89.rotate_q, hP.1.eq, mul_one, hP.2.1]
  have ha : 0 ≤ ∑ i, ‖z i‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hb : 0 ≤ ∑ i, ‖v i‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h := hs z hz x y
  change 2 * ‖star v ⬝ᵥ P *ᵥ v‖ ^ 2 ≤ (∑ i, ‖z i‖ ^ 2) * (∑ i, ‖v i‖ ^ 2) at h
  rw [← SC89.q_dot, hq, sqLength, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha] at h
  change 2 * SC89.q P v ≤ SC89.q 1 v
  rw [hq, sqLength, sqLength, Complex.le_def]
  simp only [Complex.re_ofNat, Complex.im_ofNat, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero, and_true]
  rcases ha.eq_or_lt with he|hp
  · rw [← he, mul_zero]; exact hb
  · apply (mul_le_mul_iff_left₀ hp).mp
    rw [mul_assoc, ← pow_two, mul_comm (∑ i, ‖v i‖ ^ 2)]
    exact h

/-- In coordinates, apply the identity on the first factor and Uᴴ on the second. -/
def unrotate (U : Matrix A A ℂ) (z : A × A → ℂ) (i j : A) : ℂ :=
  ∑ k, conj (U k j) * z (i, k)

def rotatedSkew (P : Op A) : Prop :=
  ∃ U : Matrix A A ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
    ∀ z : A × A → ℂ, P *ᵥ z = z ↔ ∀ i j, unrotate U z i j = -unrotate U z j i

private lemma unrotate_swap (U : Matrix A A ℂ) (hu : Uᴴ * U = 1)
    (z : A × A → ℂ) (i j : A) :
    unrotate U (swapU U *ᵥ z) i j = unrotate U z j i := by
  have row : (fun k => (swapU U *ᵥ z) (i, k)) = U *ᵥ (fun k => unrotate U z k i) := by
    funext k
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, swapU, Matrix.of_apply,
      unrotate, mul_sum, mul_assoc]
  change (Uᴴ *ᵥ (fun k => (swapU U *ᵥ z) (i, k))) j = _
  rw [row, mulVec_mulVec, hu, one_mulVec]

private lemma unrotate_inj (U : Matrix A A ℂ) (hu : U * Uᴴ = 1)
    (z w : A × A → ℂ) (h : ∀ i j, unrotate U z i j = unrotate U w i j) : z = w := by
  funext p
  have row : Uᴴ *ᵥ (fun k => z (p.1, k)) = Uᴴ *ᵥ (fun k => w (p.1, k)) :=
    funext (h p.1)
  have eq := congrArg (fun v => U *ᵥ v) row
  simp only [mulVec_mulVec, hu, one_mulVec] at eq
  exact congrFun eq p.2

private lemma fixed_iff_neg (z : A × A → ℂ) :
    P *ᵥ z = z ↔ ((1 : Op A) - (2 : ℂ) • P) *ᵥ z = -z := by
  rw [sub_mulVec, one_mulVec, smul_mulVec]
  constructor
  · intro h
    rw [h, two_smul]
    abel
  · intro h
    funext p
    have e := congrFun h p
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply] at e
    linear_combination -e / 2

theorem rotatedSkew_of_anti (h : anti P) : rotatedSkew P := by
  obtain ⟨U, hul, hur, he⟩ := h
  refine ⟨U, hul, hur, ?_⟩
  intro z
  rw [fixed_iff_neg, he]
  have hn (i j : A) : unrotate U (-z) i j = -unrotate U z i j := by
    simp [unrotate, mul_neg, sum_neg_distrib]
  constructor
  · intro h i j
    rw [← unrotate_swap U hul z j i, h, hn]
  · intro h
    apply unrotate_inj U hur
    intro i j
    rw [unrotate_swap U hul, hn]
    exact h j i

private lemma trace_of_projection (hi : P * P = P) : P.trace = (P.rank : ℂ) := by
  have h : LinearMap.IsProj P.toLin'.range P.toLin' := by
    refine ⟨fun v => ⟨v, rfl⟩, ?_⟩
    rintro _ ⟨v, rfl⟩
    rw [← Matrix.toLin'_mul_apply, hi]
  have eq := h.trace
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (A × A)),
      LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin'] at eq
  exact eq

theorem proj_of_rank (hh : P.IsHermitian) (hi : P * P = P)
    (hr : P.rank = Fintype.card A * (Fintype.card A - 1) / 2) : proj P := by
  refine ⟨hh, hi, ?_⟩
  rw [trace_of_projection hi, hr, eq_sub_iff_add_eq]
  have count (n : ℕ) : 2 * (n * (n-1) / 2) + n = n^2 := by
    rw [Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
    cases n with
    | zero => simp
    | succ m => simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]; ring
  exact_mod_cast count (Fintype.card A)

#print axioms prodBound_of_schmidt
#print axioms rotatedSkew_of_anti
#print axioms proj_of_rank
end SC92
end
