import Paper94

open Finset Matrix Complex
open scoped ComplexConjugate
noncomputable section
namespace W93
variable {A I D : Type} [DecidableEq D] [Fintype I]

theorem sameLabelSign (x : A → Word I D) {p q : Pair A I D} (h : label x p = label x q) :
    kernel x p q = weight (label x p) * (-1:ℝ)^distW (x p.1) (x q.1) := by
  rw [← kernel_diag x p, kernel, kernel, distW, ← prod_const, prod_filter, ← prod_mul_distrib]
  apply prod_congr rfl
  intro a _
  by_cases h₁ : x p.1 a = p.2 a
  · have h₂ : x q.1 a = q.2 a := by
      by_contra he
      obtain ⟨u,v⟩ := mismatch h.symm he
      exact he (u.trans (h₁.trans v.symm))
    by_cases eq : p.2 a = q.2 a <;> norm_num [localEntry,h₁,h₂,eq]
  · obtain ⟨u,v⟩ := mismatch h h₁
    norm_num [localEntry,← u,← v,h₁]

namespace Examples
abbrev T := Pair (Fin 6) (Fin 4) (Fin 3)
abbrev Col := Word (Fin 4) (Fin 3)
def leftMat (t : Fin 3 → T) (v : Fin 3 → ℝ) : Matrix (Fin 6) (Fin 3) ℂ :=
  fun i k => if i = (t k).1 then (v k : ℂ) else 0

def rightMat (t : Fin 3 → T) : Matrix (Fin 3) Col ℂ :=
  fun k y => if y = (t k).2 then 1 else 0

def witness (t : Fin 3 → T) (v : Fin 3 → ℝ) := leftMat t v * rightMat t

theorem witness_entry (t : Fin 3 → T) (v : Fin 3 → ℝ) (p : T) :
    witness t v p.1 p.2 = ∑ k, if p = t k then (v k : ℂ) else 0 := by
  rw [witness, Matrix.mul_apply]
  apply sum_congr rfl
  intro k _
  by_cases h : p.1 = (t k).1 <;> simp [leftMat,rightMat,Prod.ext_iff,h]

theorem witness_value (t : Fin 3 → T) (v : Fin 3 → ℝ) (h : Function.Injective t) :
    form six (witness t v) = ∑ i, ∑ j, v i * kernel six (t i) (t j) * v j := by
  let S := univ.image t
  let C := witness t v
  have hz (p : T) (hp : p ∉ S) : C p.1 p.2 = 0 := by
    rw [show C = witness t v from rfl, witness_entry]
    exact sum_eq_zero fun k _ => ite_eq_right (fun he => hp (mem_image.mpr ⟨k,mem_univ _,he.symm⟩))
  have hw (i : Fin 3) : C (t i).1 (t i).2 = (v i : ℂ) := by
    simp [C,witness_entry,h.eq_iff]
  let m := fun p q : T => kernel six p q * (conj (C p.1 p.2) * C q.1 q.2).re
  change (∑ p, ∑ q, m p q) = _
  calc
    _ = ∑ p ∈ S, ∑ q, m p q := by
      symm
      exact Finset.sum_subset (subset_univ _) fun p _ hp => by simp [m,hz p hp]
    _ = ∑ p ∈ S, ∑ q ∈ S, m p q := by
      refine sum_congr rfl fun p _ => ?_
      symm
      exact Finset.sum_subset (subset_univ _) fun q _ hq => by simp [m,hz q hq]
    _ = _ := by
      unfold S
      rw [sum_image h.injOn]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sum_image h.injOn]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [m,hw]
      ring

theorem negative_rank (t : Fin 3 → T) (v : Fin 3 → ℝ) (h : form six (witness t v) < 0) :
    (witness t v).rank = 3 := by
  have upper : (witness t v).rank ≤ 3 := by
    unfold witness
    apply (rank_mul_le_left _ _).trans
    simpa using (leftMat t v).rank_le_card_width
  have lower : ¬ (witness t v).rank ≤ 2 := fun hr => (not_le_of_gt h) (six_endpoint _ hr)
  omega

theorem six_rank_three :
    form six (witness tripleA ![1,-1,-1]) = -12 ∧
    form six (witness tripleB (fun _ => 1)) = -6 ∧
    (witness tripleA ![1,-1,-1]).rank = 3 ∧
    (witness tripleB (fun _ => 1)).rank = 3 := by
  have injA : Function.Injective tripleA := by
    have h : ∀ i j, (tripleA i).1 = (tripleA j).1 → i = j := by decide
    exact fun i j e => h i j (congrArg Prod.fst e)
  have injB : Function.Injective tripleB := by
    have h : ∀ i j, (tripleB i).1 = (tripleB j).1 → i = j := by decide
    exact fun i j e => h i j (congrArg Prod.fst e)
  have ha := (witness_value tripleA ![1,-1,-1] injA).trans six_negative_principal_forms.1
  have hb : form six (witness tripleB (fun _ => 1)) = -6 := by
    rw [witness_value _ _ injB]
    simpa using six_negative_principal_forms.2
  exact ⟨ha,hb,negative_rank _ _ (by rw [ha];norm_num),negative_rank _ _ (by rw [hb];norm_num)⟩
#print axioms W93.sameLabelSign
#print axioms six_rank_three
end Examples
end W93
end
