import Rotate89
open Matrix
open scoped MatrixOrder ComplexOrder
open Complex Finset
open scoped ComplexConjugate
noncomputable section
namespace SC89
set_option maxHeartbeats 1800000
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

omit [DecidableEq A] [DecidableEq B] in
theorem pairEval (W : Matrix (A × B) (A × B) ℂ) (x : A → ℂ) (y : B → ℂ) :
    q W (fun i => x i.1 * y i.2) = q (comp W x) y := by
  simp only [q, Fintype.sum_prod_type, map_mul, comp, sl, Matrix.of_apply, mul_sum]
  rw [rearrange (fun i j s t => conj (y s) * y t * (conj (x i) * x j * W (i,s) (j,t)))]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => by ring

omit [DecidableEq A] [DecidableEq B] [Fintype B] in
theorem compHerm {W : Matrix (A × B) (A × B) ℂ} (h : W.IsHermitian) (x : A → ℂ) :
    (comp W x).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [star_def,comp, Matrix.of_apply, q, sl,map_sum,map_mul,starRingEnd_self_apply]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  have z : conj (W (b,j) (a,i)) = W (a,i) (b,j) := h.apply (a,i) (b,j)
  rw [z]
  ring

omit [DecidableEq A] [DecidableEq B] in
theorem bothPSD {W : Matrix (A × B) (A × B) ℂ} (h : W.IsHermitian)
    (p : ∀ (x : A → ℂ) (y : B → ℂ), 0 ≤ q W (fun i => x i.1 * y i.2)) :
    (∀ x, (comp W x).PosSemidef) ∧ (∀ y, (comp (flipW W) y).PosSemidef) := by
  have fh : (flipW W).IsHermitian :=
    Matrix.IsHermitian.ext fun i j => h.apply i.swap j.swap
  constructor
  · intro x
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (compHerm h x)
    intro y
    rw [←q_dot,←pairEval]
    exact p x y
  · intro y
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (compHerm fh y)
    intro x
    rw [←q_dot,←pairEval]
    apply le_of_le_of_eq (p x y)
    simp only [q, Fintype.sum_prod_type, flipW, Matrix.of_apply, Prod.swap_prod_mk]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [mul_comm (x j) (y i), mul_comm (x b) (y a)]

theorem reflection (W : Matrix (A × A) (A × A) ℂ) (h : W.IsHermitian)
    (p : ∀ (x y : A → ℂ), 0 ≤ q W (fun i => x i.1 * y i.2))
    (sq : W * W = 1) (tr : W.trace = (Fintype.card A : ℂ)) :
    (∀ x, (comp W x).rank ≤ 1) ∧ (∀ y, (comp (flipW W) y).rank ≤ 1) := by
  obtain ⟨pa,pb⟩ := bothPSD h p
  exact uniform_both W pa pb (by simp [tr,sq,Fintype.card_prod])

theorem project (P : Matrix (A × A) (A × A) ℂ) (h : P.IsHermitian)
    (p : ∀ (x y : A → ℂ), 2 * q P (fun i => x i.1 * y i.2) ≤
       q 1 (fun i : A × A => x i.1 * y i.2))
    (sq : P * P = P) (tr : 2*P.trace = (Fintype.card A : ℂ)^2 - (Fintype.card A : ℂ)) :
    let W := 1 - (2:ℂ) • P
    (∀ x, (comp W x).rank ≤ 1) ∧ (∀ y, (comp (flipW W) y).rank ≤ 1) := by
  apply reflection
  · change (1-(2:ℂ) • P)ᴴ = _
    simp [h.eq]
  · intro x y
    have qlin (v : A × A → ℂ) : q (1 - (2:ℂ) • P) v = q 1 v - 2*q P v := by
      simp only [q,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,mul_sub,sum_sub_distrib,mul_sum]
      congr 1
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [qlin]
    exact sub_nonneg.mpr (p x y)
  · simp only [mul_sub,sub_mul,mul_add,add_mul,sq,one_mul,mul_one,two_smul]
    abel
  · simp only [trace_sub, trace_one, Fintype.card_prod, trace_smul, smul_eq_mul, tr, Nat.cast_mul]
    ring

#print axioms bothPSD
#print axioms reflection
#print axioms project
end SC89
