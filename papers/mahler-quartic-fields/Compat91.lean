import Both91

/-! S91 R1. Theorem 9's polynomial and subfield predicates agree with Mathlib. -/
namespace K91
open Polynomial

theorem integralCompat {K : Type} [Field K] [CharZero K] (z : K) :
    Nine91.Integral z ↔ IsIntegral ℤ z := by
  constructor
  · rintro ⟨n,_,u,he⟩
    refine ⟨X^n + ∑ i ∈ Finset.range n, C (u i)*X^i, monic_X_pow_add ?_, ?_⟩
    · apply lt_of_le_of_lt (degree_sum_le _ _)
      apply (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr
      intro i hi
      exact lt_of_le_of_lt (degree_C_mul_X_pow_le i (u i))
        (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi))
    · rw [← aeval_def]
      simpa using he
  · intro h
    refine ⟨_, minpoly.natDegree_pos h, (minpoly ℤ z).coeff, ?_⟩
    have he := minpoly.aeval ℤ z
    rw [aeval_def, eval₂_eq_sum_range, Finset.sum_range_succ,
      (minpoly.monic h).coeff_natDegree, map_one, one_mul, add_comm] at he
    simpa using he

theorem generatesCompat {K : Type} [Field K] [Algebra ℚ K] (z : K) :
    Nine91.Generates z ↔ IntermediateField.adjoin ℚ ({z} : Set K) = ⊤ := by
  constructor
  · intro h
    apply top_unique
    intro x _
    exact h (IntermediateField.adjoin ℚ ({z} : Set K)).toSubfield
      (IntermediateField.subset_adjoin ℚ {z} (Set.mem_singleton z)) x
  · intro h L hz x
    have sub : ∀ q : ℚ, algebraMap ℚ K q ∈ L := by
      intro q
      have e : q = (q.num : ℚ) / q.den := by simpa using (Rat.cast_def (K:=ℚ) q)
      rw [e, map_div₀, map_intCast, map_natCast]
      exact div_mem (intCast_mem L _) (natCast_mem L _)
    have le : IntermediateField.adjoin ℚ ({z} : Set K) ≤ L.toIntermediateField sub :=
      IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hz)
    rw [h] at le
    exact le (IntermediateField.mem_top (x:=x))

#print axioms integralCompat
#print axioms generatesCompat
end K91
