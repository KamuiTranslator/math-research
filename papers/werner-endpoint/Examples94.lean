import Words94

open Finset Matrix
namespace W93.Examples

def five : Fin 5 → Word (Fin 4) (Fin 3) :=
  ![![0, 0, 0, 0], ![1, 1, 0, 0], ![1, 0, 1, 1],
    ![1, 2, 0, 0], ![2, 0, 2, 2]]

def seven : Fin 7 → Word (Fin 4) (Fin 3) :=
  ![![0, 0, 0, 0], ![1, 1, 0, 0], ![1, 0, 1, 0],
    ![1, 0, 0, 1], ![1, 2, 0, 0], ![1, 0, 2, 0], ![1, 0, 0, 2]]

def ones : Word (Fin 4) (Fin 3) := ![1, 1, 1, 1]

private theorem frame_of_check {m : ℕ} {x : Fin m → Word (Fin 4) (Fin 3)}
    (distinct : ∀ i j, i ≠ j → ∃ k, x i k ≠ x j k)
    (triple : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      ∃ a, x i a ≠ x j a ∧ x i a ≠ x k a) : frame x := by
  refine ⟨?_, triple⟩
  intro i j e
  by_contra h
  obtain ⟨k, hk⟩ := distinct i j h
  exact hk (congrFun e k)

theorem five_frame : frame five := frame_of_check (by decide) (by decide)
theorem seven_frame : frame seven := frame_of_check (by decide) (by decide)

theorem five_not_separated : ¬ separated five := by
  intro h
  have bad : ¬ ∃ a, five 0 a ≠ five 1 a ∧ five 0 a ≠ five 2 a ∧
      five 1 a ≠ five 2 a := by decide
  exact bad (h.2 0 1 2 (by decide) (by decide) (by decide))

theorem five_all_symbols : ∀ k d, ∃ i, five i k = d := by decide

private instance {m : ℕ} (x : Fin m → Word (Fin 4) (Fin 3))
    (i : Fin m) (y : Word (Fin 4) (Fin 3)) (j : Fin m) :
    Decidable (within x i y j) := by unfold within; infer_instance

private def dist4 (u v : Word (Fin 4) (Fin 3)) : ℕ :=
  (if u 0 ≠ v 0 then 1 else 0) +
  ((if u 1 ≠ v 1 then 1 else 0) +
  ((if u 2 ≠ v 2 then 1 else 0) + (if u 3 ≠ v 3 then 1 else 0)))

private theorem dist4_eq (u v : Word (Fin 4) (Fin 3)) : dist4 u v = distW u v := by
  have h : (∑ a : Fin 4, if u a ≠ v a then 1 else 0 : ℕ) = distW u v := by
    simp only [distW, Finset.sum_boole, Nat.cast_id]
  simpa [dist4, Fin.sum_univ_succ] using h

/-- Each integral unit is one eighth of the positive diagonal contribution. -/
private def units {m : ℕ} (x : Fin m → Word (Fin 4) (Fin 3))
    (i : Fin m) (y : Word (Fin 4) (Fin 3)) (j : Fin m) : ℕ :=
  if within x i y j then 2 ^ (4 - dist4 (x i) (x j)) else 0

private theorem units_eq {m : ℕ} (x : Fin m → Word (Fin 4) (Fin 3))
    (i : Fin m) (y : Word (Fin 4) (Fin 3)) (j : Fin m) :
    (units x i y j : ℝ) = 8 * share x i y j := by
  by_cases h : within x i y j
  · simp [units, share, h, dist4_eq]
    have bound : distW (x i) (x j) ≤ 4 := by
      unfold distW
      exact le_trans (Finset.card_le_univ _) (by simp)
    generalize distW (x i) (x j) = n at *
    interval_cases n <;> norm_num
  · simp [units, share, h]

private theorem total_units {m : ℕ} (x : Fin m → Word (Fin 4) (Fin 3))
    (i : Fin m) (y : Word (Fin 4) (Fin 3)) :
    ((∑ j, units x i y j : ℕ) : ℝ) = 8 * ∑ j, share x i y j := by
  rw [Finset.mul_sum, Nat.cast_sum]
  simp_rw [units_eq]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem five_budget : ∀ (i : Fin 5) (a b c d : Fin 3),
    ∑ j, units five i ![a, b, c, d] j ≤ 8 := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  decide

theorem five_capacity : capacity five := by
  intro i y
  have hy : y = ![y 0, y 1, y 2, y 3] := by funext k; fin_cases k <;> rfl
  have h := five_budget i (y 0) (y 1) (y 2) (y 3)
  rw [← hy] at h
  have hr : ((∑ j, units five i y j : ℕ) : ℝ) ≤ 8 := by exact_mod_cast h
  rw [total_units] at hr
  linarith

theorem five_charge_split :
    share five 0 ones 1 = 1 / 2 ∧ share five 0 ones 2 = 1 / 4 ∧
    ∑ j, share five 0 ones j = 3 / 4 := by
  have h : units five 0 ones 1 = 4 ∧ units five 0 ones 2 = 2 ∧
      ∑ j, units five 0 ones j = 6 := by
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    decide
  have ha := units_eq five 0 ones 1
  have hb := units_eq five 0 ones 2
  have ht := total_units five 0 ones
  rw [h.1] at ha
  rw [h.2.1] at hb
  rw [h.2.2] at ht
  norm_num at ha hb ht
  exact ⟨by linarith, by linarith, by linarith⟩

theorem seven_charge_split :
    share seven 0 ones 1 = 1 / 2 ∧ share seven 0 ones 2 = 1 / 2 ∧
    share seven 0 ones 3 = 1 / 2 ∧ ∑ j, share seven 0 ones j = 3 / 2 := by
  have h : units seven 0 ones 1 = 4 ∧ units seven 0 ones 2 = 4 ∧
      units seven 0 ones 3 = 4 ∧ ∑ j, units seven 0 ones j = 12 := by
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    decide
  have ha := units_eq seven 0 ones 1
  have hb := units_eq seven 0 ones 2
  have hc := units_eq seven 0 ones 3
  have ht := total_units seven 0 ones
  rw [h.1] at ha
  rw [h.2.1] at hb
  rw [h.2.2.1] at hc
  rw [h.2.2.2] at ht
  norm_num at ha hb hc ht
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem seven_not_capacity : ¬ capacity seven := by
  intro h
  have h0 := h 0 ones
  rw [seven_charge_split.2.2.2] at h0
  norm_num at h0

#print axioms five_frame
#print axioms five_not_separated
#print axioms five_all_symbols
#print axioms five_capacity
#print axioms five_charge_split
#print axioms seven_frame
#print axioms seven_charge_split
#print axioms seven_not_capacity

end W93.Examples
