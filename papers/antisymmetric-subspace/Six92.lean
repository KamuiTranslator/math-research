import Wick92

open Matrix Finset
open scoped ComplexConjugate

noncomputable section
namespace SC92

variable {A : Type} [Fintype A] [DecidableEq A]
set_option maxHeartbeats 3000000

private theorem wickSum₆ (w : Wick A) (f : (A → ℂ) → A → ℂ) :
    w.E (fun x => ∑ i, f x i) = ∑ i, w.E (fun x => f x i) := by
  rw [← map_sum]
  congr 1
  funext x
  simp only [Finset.sum_apply]

private theorem wickMul₆ (w : Wick A) (f : (A → ℂ) → ℂ) (a : ℂ) :
    w.E (fun x => f x * a) = w.E f * a := by
  rw [mul_comm (w.E f), ← smul_eq_mul, ← map_smul]
  congr 1
  funext x
  exact mul_comm _ _

private theorem pair₆ (w : Wick A) (i j k l s t : A) (a b : ℂ) :
    (Fintype.card A:ℂ) * ((Fintype.card A:ℂ)+1) * ((Fintype.card A:ℂ)+2) *
      w.E (fun x => conj (x i) * x j * x k * a * conj (conj (x l) * x s * x t * b)) =
      (δ i l * δ j s * δ k t + δ i l * δ j t * δ k s +
       δ i j * δ k s * δ l t + δ i j * δ k t * δ l s +
       δ i k * δ j s * δ l t + δ i k * δ j t * δ l s) * (a * conj b) := by
  rw [← w.six, mul_assoc _ (w.E _) (a * conj b), ← wickMul₆]
  congr 1
  apply congrArg w.E
  funext x
  simp only [map_mul, starRingEnd_self_apply]
  ring

/-- For symmetric input indices, two of the six contractions give the
squared Frobenius norm and four give the squared norm of the partial trace. -/
theorem six_contract (w : Wick A) (T : Op A)
    (sym : ∀ (i j : A × A), T i j = T i j.swap) :
    (Fintype.card A:ℂ) * ((Fintype.card A:ℂ)+1) * ((Fintype.card A:ℂ)+2) *
      w.E (fun x => normV (cubic T x)) = 2 * normM T + 4 * normM (ptr T) := by
  simp only [normV, cubic, map_sum]
  simp only [sum_mul]
  simp only [mul_sum, wickSum₆, pair₆, add_mul, sum_add_distrib]
  simp only [δ, ite_mul, zero_mul, one_mul, sum_ite_irrel, Fintype.sum_ite_eq,
    sum_const_zero]
  have direct : (∑ b, ∑ i, ∑ j, ∑ k, T (i,b) (j,k) * conj (T (i,b) (j,k))) = normM T := by
    rw [sum_comm]
    simp only [normM, Fintype.sum_prod_type]
  have exchange : (∑ b, ∑ i, ∑ j, ∑ k, T (i,b) (j,k) * conj (T (i,b) (k,j))) = normM T := by
    rw [← direct]
    refine sum_congr rfl fun b _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
      sum_congr rfl fun k _ => ?_
    rw [show T (i,b) (k,j) = T (i,b) (j,k) from sym (i,b) (k,j)]
  have partialNorm :
      (∑ b, ∑ i, ∑ k, ∑ l, T (i,b) (i,k) * conj (T (l,b) (l,k))) = normM (ptr T) := by
    simp only [normM, ptr, SC89.part, SC89.flipW, Matrix.of_apply, Prod.swap_prod_mk, map_sum]
    simp only [sum_mul]
    simp only [mul_sum]
    exact sum_congr rfl fun b _ => sum_comm
  have swapIndex (b i k : A) : T (i,b) (k,i) = T (i,b) (i,k) := sym (i,b) (k,i)
  have partialRev :
      (∑ b, ∑ i, ∑ k, ∑ l, T (i,b) (i,k) * conj (T (l,b) (k,l))) = normM (ptr T) := by
    rw [← partialNorm]
    refine sum_congr rfl fun b _ => sum_congr rfl fun i _ => sum_congr rfl fun k _ =>
      sum_congr rfl fun l _ => ?_
    rw [swapIndex b l k]
  rw [direct, exchange]
  simp only [swapIndex, partialNorm, partialRev]
  ring

#print axioms six_contract
end SC92
end
