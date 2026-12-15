import Wick92
open Matrix Finset
open scoped ComplexConjugate
noncomputable section
namespace SC92
variable {A : Type} [Fintype A] [DecidableEq A]

/-- Pair the two transposed entries before summing. Hermitian symmetry and
    anticommutation with the flip give the two signs in the parallelogram law. -/
theorem sym_norm {M : Op A} (h : normal M) : 2 * normM (symIn M) = normM M := by
  let f := fun i j => symIn M i j * conj (symIn M i j)
  let g := fun i j => M i j * conj (M i j)
  have pair (i j : A × A) : 2 * (f i j + f j i) = g i j + g i j.swap := by
    have ha : M j i = conj (M i j) := (h.1.apply j i).symm
    have hb : M j i.swap = -M j.swap i := congrArg (fun T => T j.swap i) h.2.1
    have hc : M j.swap i = conj (M i j.swap) := (h.1.apply j.swap i).symm
    simp only [f, g, symIn, Matrix.of_apply, ha, hb, hc, map_div₀, map_add, map_neg,
      map_ofNat, starRingEnd_self_apply]
    ring
  have reorder (i : A × A) : (∑ j : A × A, g i j.swap) = ∑ j, g i j :=
    Equiv.sum_comp (Equiv.prodComm A A) (g i)
  have e : 2 * ((∑ i, ∑ j, f i j) + (∑ i, ∑ j, f j i)) =
      (∑ i, ∑ j, g i j) + (∑ i, ∑ j : A × A, g i j.swap) := by
    simp only [← sum_add_distrib, mul_sum, pair]
  rw [sum_comm (f := fun i j => f j i)] at e
  simp only [reorder] at e
  change 2 * (∑ i, ∑ j, f i j) = ∑ i, ∑ j, g i j
  linear_combination e / 2

theorem sym_ptr {M : Op A} (h : normal M) :
    4 * normM (ptr (symIn M)) = normM (ptr M) := by
  have right (i j : A × A) : (M * F A) i j = M i j.swap := by
    simp [Matrix.mul_apply, F, mul_ite]
  have half (i j : A) : ptr (symIn M) i j = ptr M i j / 2 := by
    have hz : ptr (M * F A) i j = 0 := congrArg (fun T => T i j) h.2.2
    simp only [ptr, SC89.part, SC89.flipW, Matrix.of_apply, right] at hz
    simp only [ptr, SC89.part, SC89.flipW, Matrix.of_apply, symIn, ← sum_div,
      sum_add_distrib, hz, add_zero]
  simp only [normM, mul_sum, half, map_div₀, map_ofNat]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [DecidableEq A] in
theorem sym_cubic (M : Op A) (x : A → ℂ) : cubic (symIn M) x = SC89.comp M x *ᵥ x := by
  funext b
  have row (i : A) :
      (∑ j, ∑ k, conj (x i) * x j * x k * symIn M (i,b) (j,k)) =
        ∑ j, ∑ k, conj (x i) * x j * x k * M (i,b) (j,k) := by
    let f := fun j k => conj (x i) * x j * x k * M (i,b) (j,k)
    have pair (j k : A) : conj (x i) * x j * x k * symIn M (i,b) (j,k) =
        (f j k + f k j) / 2 := by
      simp only [symIn, Matrix.of_apply, Prod.swap_prod_mk, f]
      ring
    simp only [pair, ← sum_div, sum_add_distrib]
    rw [sum_comm (f := fun j k => f k j)]
    change _ = ∑ j, ∑ k, f j k
    ring
  simp only [cubic, row, mulVec, dotProduct, SC89.comp, SC89.q, SC89.sl, Matrix.of_apply,
    sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

#print axioms sym_norm
#print axioms sym_ptr
#print axioms sym_cubic
end SC92
end
