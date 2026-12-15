import Cancel89
import Mathlib.Analysis.Matrix.Order
open Matrix
open scoped MatrixOrder ComplexOrder
open Complex Finset
open scoped ComplexConjugate
noncomputable section
namespace SC89
set_option maxHeartbeats 1800000
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem spectralG {M : Matrix A A ℂ} (h : M.PosSemidef) :
    G M = ∑ i, ∑ j, if i=j then 0 else
      (RCLike.ofReal (h.isHermitian.eigenvalues i) : ℂ) *
       RCLike.ofReal (h.isHermitian.eigenvalues j) := by
  let v : A → ℂ := RCLike.ofReal ∘ h.isHermitian.eigenvalues
  have tr2 : (M * M).trace = ∑ i, v i * v i := by
    let U := h.isHermitian.eigenvectorUnitary
    calc
      _ = (Unitary.conjStarAlgAut ℂ _ U (diagonal v * diagonal v)).trace := by
        rw [map_mul]
        exact congrArg Matrix.trace (congrArg₂ (· * ·) h.isHermitian.spectral_theorem h.isHermitian.spectral_theorem)
      _ = _ := by
        rw [Unitary.conjStarAlgAut_apply, trace_mul_cycle, U.property.1, one_mul,
          diagonal_mul_diagonal, trace_diagonal]
  unfold G
  rw [tr2, h.isHermitian.trace_eq_sum_eigenvalues, Finset.sum_mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  change (∑ j, v i * v j) - v i * v i = ∑ j, if i=j then 0 else v i * v j
  conv_lhs => rhs; rw [← Fintype.sum_ite_eq i (fun j => v i * v j)]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  split <;> simp

theorem rankCriterion {M : Matrix A A ℂ} (h : M.PosSemidef) :
    0 ≤ G M ∧ (G M = 0 ↔ M.rank ≤ 1) := by
  classical
  let v : A → ℂ := RCLike.ofReal ∘ h.isHermitian.eigenvalues
  let f := fun (i j : A) => if i=j then (0:ℂ) else v i * v j
  have v0 (i : A) : 0 ≤ v i := (RCLike.ofReal_nonneg).mpr (h.eigenvalues_nonneg i)
  have f0 (i j : A) : 0 ≤ f i j := by
    unfold f
    split
    · exact le_rfl
    · exact mul_nonneg (v0 i) (v0 j)
  have row (i : A) : 0 ≤ ∑ j, f i j := sum_nonneg fun j _ => f0 i j
  rw [spectralG h,h.isHermitian.rank_eq_card_non_zero_eigs, Fintype.card_le_one_iff]
  refine ⟨sum_nonneg fun i _ => row i, ?_⟩
  constructor
  · intro hz i j
    have ri := (sum_eq_zero_iff_of_nonneg fun k _ => row k).mp hz i.val (mem_univ _)
    have z := (sum_eq_zero_iff_of_nonneg fun k _ => f0 i.val k).mp ri j.val (mem_univ _)
    apply Subtype.ext
    by_contra ne
    simp [f,ne,v,i.property,j.property] at z
  · intro hc
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    by_cases hi : h.isHermitian.eigenvalues i = 0
    · simp [hi]
    by_cases hj : h.isHermitian.eigenvalues j = 0
    · simp [hj]
    exact ite_eq_left (congrArg Subtype.val (hc ⟨i,hi⟩ ⟨j,hj⟩))

theorem phase_nonneg (f : (A → ℂ) → ℂ) (hf : ∀ x, 0 ≤ f x) :
    0 ≤ (∑ x : A → ZMod 4, f (phi x)) / (Fintype.card (A → ZMod 4) : ℂ) :=
  div_nonneg (sum_nonneg fun _ _ => hf _) (Nat.cast_nonneg _)

theorem avg_nonneg (f : (A → ℂ) → ℂ) (hf : ∀ x, 0 ≤ f x) : 0 ≤ avg f :=
  add_nonneg (sum_nonneg fun _ _ => hf _) (phase_nonneg f hf)

theorem equality_basis (f : (A → ℂ) → ℂ) (hf : ∀ x, 0 ≤ f x) (h : avg f = 0) (i : A) :
    f (d i) = 0 := by
  have hz := le_antisymm (show ∑ j, f (d j) ≤ 0 from
    (le_add_of_nonneg_right (phase_nonneg f hf)).trans h.le) (sum_nonneg fun _ _ => hf _)
  exact (sum_eq_zero_iff_of_nonneg fun _ _ => hf _).mp hz i (mem_univ _)

theorem two_zero (W : Matrix (A × B) (A × B) ℂ)
    (p : ∀ x, (comp W x).PosSemidef) (q' : ∀ y, (comp (flipW W) y).PosSemidef)
    (h : G W = 0) :
    avg (fun x => G (comp W x)) = 0 ∧ avg (fun y => G (comp (flipW W) y)) = 0 := by
  have a := avg_nonneg (fun x => G (comp W x)) fun x => (rankCriterion (p x)).1
  have b := avg_nonneg (fun y => G (comp (flipW W) y)) fun y => (rankCriterion (q' y)).1
  have hz := cancellation W
  rw [h,mul_zero] at hz
  exact ⟨le_antisymm ((le_add_of_nonneg_right b).trans hz.le) a,
    le_antisymm ((le_add_of_nonneg_left a).trans hz.le) b⟩
#print axioms rankCriterion
#print axioms two_zero
end SC89
