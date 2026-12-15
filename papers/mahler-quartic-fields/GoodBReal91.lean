import GoodB91

/-! S91 R1, paper R3 §4, Lemma 6 for real Y. Removing the left
    endpoint of the integer interval loses at most one element. -/

namespace GoodBReal91
open Finset

theorem many : ∃ Y₀ : ℝ, ∀ Y : ℝ, Y = 1 ∨ Y₀ ≤ Y →
    ∃ S : Finset ℕ, Y ≤ 96 * (S.card : ℝ) ∧ (Y = 1 → S = {1}) ∧
    ∀ b ∈ S, Y ≤ (b : ℝ) ∧ (b : ℝ) ≤ 2*Y ∧ Box90.free (b^2+1) ∧
      (∑ p ∈ (b^2+1).primeFactors.filter (fun p : ℕ => 3 ≤ p), 1/(Nat.cast p : ℝ)) ≤ 1/2 := by
  obtain ⟨N, manyNat⟩ := GoodB91.many
  refine ⟨(N:ℝ)+98, ?_⟩
  intro Y hY
  rcases hY with rfl|hY
  · refine ⟨{1}, by norm_num, fun _ => rfl, ?_⟩
    intro b hb
    obtain rfl := mem_singleton.mp hb
    refine ⟨by norm_num, by norm_num, ?_, ?_⟩
    · intro d hd
      have h : d^2 ≤ 2 := Nat.le_of_dvd (by decide) hd
      have pos : d ≠ 0 := by intro e; subst d; norm_num at hd
      have : 1 ≤ d := by omega
      nlinarith
    · have e : (1^2+1:ℕ).primeFactors = {2} := by
        ext p
        rw [Nat.mem_primeFactors, mem_singleton]
        constructor
        · rintro ⟨pr,di,_⟩
          exact (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp di
        · rintro rfl
          exact ⟨Nat.prime_two,by decide,by decide⟩
      have t : ({2} : Finset ℕ).filter (fun p : ℕ => 3 ≤ p) = ∅ := by decide
      rw [e,t,sum_empty]
      norm_num
  · let n := ⌊Y⌋₊
    have large : 98 ≤ Y := by linarith [Nat.cast_nonneg (α:=ℝ) N]
    have lo : N ≤ n := Nat.le_floor (by linarith : (N:ℝ) ≤ Y)
    have upper : (n:ℝ) ≤ Y := Nat.floor_le (by linarith : 0 ≤ Y)
    have lower : Y < (n:ℝ)+1 := Nat.lt_floor_add_one Y
    obtain ⟨S,card,ok⟩ := manyNat n (Or.inr lo)
    refine ⟨S.erase n, ?_, (by intro e; linarith), ?_⟩
    · have cut : S.card ≤ (S.erase n).card + 1 := by
        by_cases hn : n ∈ S
        · rw [card_erase_of_mem hn]
          omega
        · rw [erase_eq_of_notMem hn]
          omega
      have h : (n:ℝ) ≤ 48 * ((S.erase n).card + (1:ℝ)) := by
        exact_mod_cast card.trans (Nat.mul_le_mul_left 48 cut)
      linarith
    · intro b hb
      obtain ⟨ne,mem⟩ := mem_erase.mp hb
      obtain ⟨lb,ub,sq,cost⟩ := ok b mem
      have l : (n:ℝ)+1 ≤ b := by exact_mod_cast (show n+1 ≤ b by omega)
      have u : (b:ℝ) ≤ 2*(n:ℝ) := by exact_mod_cast ub
      exact ⟨lower.le.trans l,by linarith,sq,cost⟩

#print axioms many
end GoodBReal91
