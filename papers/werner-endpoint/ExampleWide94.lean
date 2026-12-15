import Examples94

open Finset Matrix
namespace W93.Examples

/-- The last row breaks the repeated coordinate partition of the five-row example. -/
def six : Fin 6 → Word (Fin 4) (Fin 3) :=
  ![![0, 0, 0, 0], ![1, 1, 0, 0], ![1, 0, 1, 1],
    ![1, 2, 0, 0], ![2, 0, 2, 2], ![2, 0, 1, 0]]

theorem six_frame : frame six := by
  have distinct : ∀ i j : Fin 6, i ≠ j → ∃ k, six i k ≠ six j k := by decide
  refine ⟨?_, by decide⟩
  intro i j e
  by_contra h
  obtain ⟨k, hk⟩ := distinct i j h
  exact hk (congrFun e k)

theorem six_not_separated : ¬ separated six := by
  intro h
  have bad : ¬ ∃ a, six 0 a ≠ six 1 a ∧ six 0 a ≠ six 2 a ∧
      six 1 a ≠ six 2 a := by decide
  exact bad (h.2 0 1 2 (by decide) (by decide) (by decide))

theorem six_all_symbols : ∀ k d, ∃ i, six i k = d := by decide

/-- No site can be recovered from another site by any symbol map. -/
theorem six_distinct_sites (p q : Fin 4) (hpq : p ≠ q) (f : Fin 3 → Fin 3) :
    ¬ ∀ i, f (six i p) = six i q := by
  have distinguish : ∀ a b, a ≠ b → ∃ i j, six i a = six j a ∧ six i b ≠ six j b := by
    decide
  obtain ⟨i, j, he, hn⟩ := distinguish p q hpq
  intro h
  exact hn ((h i).symm.trans ((congrArg f he).trans (h j)))

/-- Exact integer eighths of the singleton contribution. -/
private def cost (i : Fin 6) (y : Word (Fin 4) (Fin 3)) (j : Fin 6) : ℕ :=
  if i ≠ j ∧ ∀ k, six j k = six i k ∨ six j k = y k then
    2 ^ (4 - distW (six i) (six j)) else 0

private theorem cost_eq (i : Fin 6) (y : Word (Fin 4) (Fin 3)) (j : Fin 6) :
    (cost i y j : ℝ) = 8 * share six i y j := by
  by_cases h : within six i y j
  · have hw : i ≠ j ∧ ∀ k, six j k = six i k ∨ six j k = y k := h
    simp [cost, hw, share, h]
    have bound : distW (six i) (six j) ≤ 4 := by
      exact le_trans (Finset.card_le_univ _) (by simp)
    generalize distW (six i) (six j) = n at *
    interval_cases n <;> norm_num
  · have hw : ¬ (i ≠ j ∧ ∀ k, six j k = six i k ∨ six j k = y k) := h
    simp [cost, hw, share, h]

private theorem cost_sum (i : Fin 6) (y : Word (Fin 4) (Fin 3)) :
    ((∑ j, cost i y j : ℕ) : ℝ) = 8 * ∑ j, share six i y j := by
  rw [Finset.mul_sum, Nat.cast_sum]
  simp_rw [cost_eq]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem six_budget : ∀ (i : Fin 6) (a b c d : Fin 3),
    ∑ j, cost i ![a, b, c, d] j ≤ 8 := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  decide

theorem six_capacity : capacity six := by
  intro i y
  have hy : y = ![y 0, y 1, y 2, y 3] := by funext k; fin_cases k <;> rfl
  have h := six_budget i (y 0) (y 1) (y 2) (y 3)
  rw [← hy] at h
  have hr : ((∑ j, cost i y j : ℕ) : ℝ) ≤ 8 := by exact_mod_cast h
  rw [cost_sum] at hr
  linarith

theorem six_charge_split : share six 0 ones 1 = 1 / 2 ∧ share six 0 ones 2 = 1 / 4 ∧
    ∑ j, share six 0 ones j = 3 / 4 := by
  have h : cost 0 ones 1 = 4 ∧ cost 0 ones 2 = 2 ∧ ∑ j, cost 0 ones j = 6 := by
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    decide
  have ha := cost_eq 0 ones 1
  have hb := cost_eq 0 ones 2
  have ht := cost_sum 0 ones
  rw [h.1] at ha
  rw [h.2.1] at hb
  rw [h.2.2] at ht
  norm_num at ha hb ht
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Triples in the two distinct labels charging (0000,1111). -/
def tripleA : Fin 3 → Pair (Fin 6) (Fin 4) (Fin 3) :=
  ![(0, ![0, 0, 1, 1]), (1, ones), (3, ![1, 2, 1, 1])]

def tripleB : Fin 3 → Pair (Fin 6) (Fin 4) (Fin 3) :=
  ![(0, ![0, 1, 0, 0]), (2, ones), (4, ![2, 1, 2, 2])]

theorem six_source_blocks :
    (∀ i, label six (tripleA i) = label six (tripleA 0)) ∧
    (∀ i, label six (tripleB i) = label six (tripleB 0)) ∧
    label six (tripleA 0) ≠ label six (tripleB 0) ∧
    cross (tripleA 0) (tripleA 1) = (0, ones) ∧
    cross (tripleB 0) (tripleB 1) = (0, ones) := by
  refine ⟨?_, ?_, ?_, rfl, rfl⟩
  · intro i; funext k; revert k i; decide
  · intro i; funext k; revert k i; decide
  · intro e
    have bad : label six (tripleA 0) 1 ≠ label six (tripleB 0) 1 := by decide
    exact bad (congrFun e 1)

def tricolourCount (t : Fin 3 → Pair (Fin 6) (Fin 4) (Fin 3)) : ℕ :=
  (univ.filter fun k => six (t 0).1 k ≠ six (t 1).1 k ∧
    six (t 0).1 k ≠ six (t 2).1 k ∧ six (t 1).1 k ≠ six (t 2).1 k).card

theorem six_odd_triples : tricolourCount tripleA = 1 ∧ tricolourCount tripleB = 3 := by
  decide

/-- A negative quadratic form on each selected principal triple. -/
theorem six_negative_principal_forms :
    (∑ i, ∑ j, (![1, -1, -1] i : ℝ) * kernel six (tripleA i) (tripleA j) *
      (![1, -1, -1] j : ℝ)) = -12 ∧
    (∑ i, ∑ j, kernel six (tripleB i) (tripleB j)) = -6 := by
  norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, kernel, localEntry,
    six, tripleA, tripleB, ones, Matrix.cons_val_succ]

#print axioms six_frame
#print axioms six_capacity
#print axioms six_not_separated
#print axioms six_all_symbols
#print axioms six_distinct_sites
#print axioms six_charge_split
#print axioms six_source_blocks
#print axioms six_odd_triples
#print axioms six_negative_principal_forms

end W93.Examples
