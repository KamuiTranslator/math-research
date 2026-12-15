import PublicClaim
import ApiCheck
open Spiral PublicClaim

theorem numerator_agrees (n : Nat) : numerator n = top n := by
  cases n with
  | zero => rfl
  | succ n =>
    by_cases h : n < 9
    · have H : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 := by omega
      rcases H with h|h|h|h|h|h|h|h|h <;> subst n <;> rfl
    · obtain ⟨j,hj⟩ : ∃ j : Nat, n = j+9 := ⟨n-9,by omega⟩
      subst n
      rfl

theorem match_oeis (e : Nat) : Explicit (rawSeq e) ∧ Series (rawSeq e) := by
  constructor
  · intro m
    simpa only [raw_sequence,Int.pow_succ,Int.pow_zero,Int.one_mul,Int.mul_assoc] using three_formulas m e
  · refine ⟨rfl, ?_⟩
    intro n
    exact (full_result.2.2 e n).trans (numerator_agrees n)
#print axioms match_oeis
