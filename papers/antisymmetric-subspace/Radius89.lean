import Reflect89
open Matrix
open scoped ComplexOrder MatrixOrder
open Complex Finset
open scoped ComplexConjugate
noncomputable section
namespace SC89
set_option maxHeartbeats 2000000
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem trace_product {U V : Matrix A A ℂ} (u : U.PosSemidef) (v : V.PosSemidef) :
    0 ≤ (U * V).trace := by
  obtain ⟨K, h⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp u.nonneg
  rw [h, ← trace_mul_cycle]
  exact (v.mul_mul_conjTranspose_same K).trace_nonneg

theorem sandwich_sq {C Z : Matrix A A ℂ}
    (hu : (C-Z).PosSemidef) (hl : (C+Z).PosSemidef) :
    (Z*Z).trace ≤ (C*C).trace := by
  have h := trace_product hu hl
  rw [sub_mul,mul_add,mul_add,trace_sub,trace_add,trace_add,trace_mul_comm C Z] at h
  exact sub_nonneg.mp (by rwa [show (C*C).trace-(Z*Z).trace =
        (C*C).trace+(Z*C).trace-((Z*C).trace+(Z*Z).trace) by ring])

omit [DecidableEq A] [DecidableEq B] [Fintype B] in
theorem part_pos {W : Matrix (A × B) (A × B) ℂ} (p : W.PosSemidef) :
    (part (flipW W)).PosSemidef := by
  have hs : part (flipW W) = ∑ i : A, W.submatrix (fun j : B => (i,j)) (fun j : B => (i,j)) := by
    ext i j
    simp [part, flipW, Matrix.sum_apply]
  rw [hs, ← Matrix.nonneg_iff_posSemidef]
  exact sum_nonneg fun i _ => (p.submatrix _).nonneg

omit [DecidableEq A] [DecidableEq B] in
theorem part_tr (W : Matrix (A × B) (A × B) ℂ) :
    (part (flipW W)).trace = W.trace := by
  simp only [part, Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, flipW,
     Matrix.of_apply, Prod.swap_prod_mk]
  rw [sum_comm]

theorem quadratic_cost {W : Matrix (A × B) (A × B) ℂ}
    (p : W.PosSemidef) :
    avg (fun x => (comp W x * comp W x).trace) ≤ 2*(W.trace*W.trace) := by
  have ht := (rankCriterion (part_pos p)).1
  unfold G at ht
  rw [part_tr] at ht
  rw [energy, two_mul]
  exact add_le_add (sub_nonneg.mp ht) (sub_nonneg.mp (rankCriterion p).1)

open scoped Kronecker
theorem part_prod (T : Matrix (A × A) (A × A) ℂ) (L : Matrix A A ℂ) :
    (T * ((1 : Matrix A A ℂ) ⊗ₖ L)).trace = (part (flipW T)*L).trace := by
  simp only [trace,diag_apply,Matrix.mul_apply, Fintype.sum_prod_type,kronecker_apply,
    part,flipW, Matrix.of_apply, Prod.swap_prod_mk, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, mul_ite, mul_zero,sum_mul, sum_ite_irrel, sum_const_zero, Fintype.sum_ite_eq']
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem other_prod (T : Matrix (A × A) (A × A) ℂ) (L : Matrix A A ℂ)
    (sw : ∀ (i j : A × A), T i.swap j.swap = T i j) :
    (T * (L ⊗ₖ (1 : Matrix A A ℂ))).trace = (part (flipW T)*L).trace := by
  rw [←part_prod]
  simp only [trace,diag_apply,Matrix.mul_apply,Fintype.sum_prod_type,kronecker_apply]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by
      rw [← sw (i,j) (k,l)]
      simp [mul_comm]

omit [DecidableEq A] in
theorem wedge_prod (T : Matrix (A × A) (A × A) ℂ) (x : A → ℂ)
    (neg : ∀ (i j : A × A), T i j.swap = -T i j) :
    let X := vecMulVec x (star x)
    (T * (X ⊗ₖ X)).trace = 0 := by
  intro X
  simp only [trace,diag_apply,Matrix.mul_apply,Fintype.sum_prod_type,kronecker_apply,X,vecMulVec_apply]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  let f := fun k l => T (i,j) (k,l) * (x k * star x i * (x l * star x j))
  have zn : (∑ k, ∑ l, f k l) = - ∑ k, ∑ l, f k l := by
    conv_lhs => rw [sum_comm]
    rw [←sum_neg_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun l _ => ?_
    have h : T (i,j) (l,k) = -T (i,j) (k,l) := neg (i,j) (k,l)
    simp only [f,h]
    ring
  apply (mul_eq_zero.mp (show (2:ℂ) * (∑ k, ∑ l, f k l) = 0 by
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp zn)).resolve_left
  norm_num

theorem gram_rest (x : A → ℂ) :
    ((star x ⬝ᵥ x) • (1 : Matrix A A ℂ) - vecMulVec x (star x)).PosSemidef := by
  by_cases hx : x = 0
  · subst x; simp; exact Matrix.PosSemidef.zero
  let a := star x ⬝ᵥ x
  have ha : 0 ≤ a := dotProduct_star_self_nonneg _
  have hn : a ≠ 0 := mt dotProduct_star_self_eq_zero.mp hx
  let X := vecMulVec x (star x)
  let S := a • (1 : Matrix A A ℂ) - X
  have sqX : X * X = a • X := by
    unfold X
    rw [vecMulVec_mul_vecMulVec]
    ext i j
    simp [vecMulVec_apply,a]
    ring
  have hS : Sᴴ = S := ((Matrix.PosSemidef.one.smul ha).isHermitian.sub
    (posSemidef_vecMulVec_self_star x).isHermitian).eq
  have sqS : Sᴴ * S = a • S := by
    rw [hS]
    unfold S
    simp only [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,sqX,smul_sub]
    abel
  have h := (posSemidef_conjTranspose_mul_self S).smul (show 0 ≤ a⁻¹ by exact inv_nonneg.mpr ha)
  rw [sqS,inv_smul_smul₀ hn] at h
  exact h

theorem anti_trace {T : Matrix (A × A) (A × A) ℂ}
    (p : T.PosSemidef) (sw : ∀ i j, T (Prod.swap i) (Prod.swap j) = T i j)
    (neg : ∀ i j, T i (Prod.swap j) = -T i j) :
    (T.trace • (1 : Matrix A A ℂ) - (2:ℂ) • part (flipW T)).PosSemidef := by
  have herm := (Matrix.PosSemidef.one.smul p.trace_nonneg).isHermitian.sub
      ((part_pos p).smul (show (0:ℂ) ≤ 2 by norm_num)).isHermitian
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg herm
  intro x
  let a := star x ⬝ᵥ x
  let X := vecMulVec x (star x)
  let I₀ : Matrix A A ℂ := 1
  let S := a • I₀ - X
  have ps : S.PosSemidef := gram_rest x
  have he : S ⊗ₖ S = a • a • (I₀ ⊗ₖ I₀) - a • (I₀ ⊗ₖ X) - a • (X ⊗ₖ I₀) + X ⊗ₖ X := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp only [S,kronecker_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply]
    ring
  have h := trace_product p (ps.kronecker ps)
  have ht : (T * (X ⊗ₖ X)).trace = 0 := wedge_prod T x neg
  rw [he] at h
  simp only [I₀, one_kronecker_one, mul_add,mul_sub,mul_smul_comm,mul_one,trace_add,trace_sub,
    trace_smul,smul_eq_mul,part_prod,other_prod T X sw,ht, add_zero] at h
  by_cases hx : x = 0
  · simp [hx]
  have hn : a ≠ 0 := mt dotProduct_star_self_eq_zero.mp hx
  have ha : 0 ≤ a := dotProduct_star_self_nonneg _
  have hh := mul_nonneg (show 0 ≤ a⁻¹ from inv_nonneg.mpr ha) h
  rw [show a*(a*T.trace)-a*(part (flipW T)*X).trace-a*(part (flipW T)*X).trace =
      a*(T.trace*a-2*(part (flipW T)*X).trace) by ring,← mul_assoc,inv_mul_cancel₀ hn,one_mul] at hh
  simp only [sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul]
  unfold X at hh
  rw [mul_vecMulVec,trace_vecMulVec,dotProduct_comm] at hh
  exact hh

theorem anti_cost {T : Matrix (A × A) (A × A) ℂ}
    (p : T.PosSemidef) (sw : ∀ i j, T (Prod.swap i) (Prod.swap j) = T i j)
    (neg : ∀ i j, T i (Prod.swap j) = -T i j) :
    2 * avg (fun x => (comp T x * comp T x).trace) ≤ 3*(T.trace*T.trace) := by
  have hv := trace_product (part_pos p) (anti_trace p sw neg)
  simp only [mul_sub, mul_smul_comm, mul_one, trace_sub, trace_smul, smul_eq_mul, part_tr] at hv
  have h := add_le_add (sub_nonneg.mp hv)
      (mul_le_mul_of_nonneg_left (sub_nonneg.mp (rankCriterion p).1) (show (0:ℂ) ≤ 2 by norm_num))
  rw [energy,mul_add,show (3:ℂ)*(T.trace*T.trace) = T.trace*T.trace + 2*(T.trace*T.trace) by ring]
  exact h

#print axioms sandwich_sq
#print axioms quadratic_cost
#print axioms anti_trace
#print axioms anti_cost
end SC89
