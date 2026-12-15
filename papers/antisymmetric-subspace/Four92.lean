import Wick92
open Matrix Complex Finset
open scoped ComplexConjugate
noncomputable section
namespace SC92
variable {A : Type} [Fintype A]

theorem normM_re (M : Matrix A A ℂ) : (normM M).re = hs2 M := by
  simp only [normM, hs2, Complex.re_sum, Complex.mul_conj, Complex.ofReal_re]

variable [DecidableEq A]

private theorem four_sum (w : Wick A) {T : Type} [Fintype T]
    (f : (A → ℂ) → T → ℂ) :
    w.E (fun x => ∑ i, f x i) = ∑ i, w.E (fun x => f x i) := by
  rw [← map_sum]
  congr 1
  funext x
  rw [Finset.sum_apply]

private theorem four_mul (w : Wick A) (f : (A → ℂ) → ℂ) (z : ℂ) :
    w.E (fun x => f x * z) = w.E f * z := by
  rw [show (fun x => f x * z) = z • f from funext fun x => mul_comm _ _,
      map_smul, smul_eq_mul, mul_comm]

set_option maxHeartbeats 1800000 in
private theorem four_slice (w : Wick A) (N : Matrix A A ℂ) :
    (Fintype.card A:ℂ) * ((Fintype.card A:ℂ)+1) *
        w.E (fun x => SC89.q N x * conj (SC89.q N x)) =
      N.trace * conj N.trace + normM N := by
  have one (i j k l : A) :
      (Fintype.card A:ℂ) * ((Fintype.card A:ℂ)+1) *
        w.E (fun x => conj (x i) * x j * N i j * (x k * conj (x l) * conj (N k l))) =
      (δ i j * δ l k + δ i k * δ l j) * (N i j * conj (N k l)) := by
    rw [← w.four i j l k, mul_assoc _ (w.E _) _, ← four_mul]
    congr 2
    funext x
    ring
  unfold SC89.q
  simp only [map_sum, map_mul, starRingEnd_self_apply, Finset.sum_mul, Finset.mul_sum,
    four_sum, one, add_mul, sum_add_distrib]
  simp only [δ, ite_mul, zero_mul, one_mul, sum_ite_irrel,
    Fintype.sum_ite_eq, Fintype.sum_ite_eq', sum_const_zero, Matrix.trace, Matrix.diag_apply,
    normM, map_sum, Finset.sum_mul, Finset.mul_sum]

theorem four_contract (w : Wick A) (M : Op A) :
    (Fintype.card A:ℂ) * ((Fintype.card A:ℂ)+1) * w.E (fun x => normM (SC89.comp M x)) =
      normM M + normM (ptr M) := by
  change _ * w.E (fun x => ∑ s, ∑ t,
    SC89.q (SC89.sl M s t) x * conj (SC89.q (SC89.sl M s t) x)) = _
  simp only [four_sum, Finset.mul_sum, four_slice, sum_add_distrib]
  rw [add_comm]
  congr 1
  · simp only [normM, SC89.sl, Matrix.of_apply, Fintype.sum_prod_type]
    exact SC89.rearrange (fun i j s t => M (i,s) (j,t) * conj (M (i,s) (j,t)))

#print axioms four_contract
#print axioms normM_re
end SC92
end
