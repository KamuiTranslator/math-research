import Uniform90
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! S91 R1, R3 §§4–5. Count discarded odd indices, with a uniform error
for all D bounded by a fixed polynomial in the interval length. -/
open Finset
namespace Qsmall91
set_option maxHeartbeats 1000000

def lost (r J : ℕ) (P : Finset ℕ) (m : ℕ → ℕ) : Finset ℕ :=
  P.biUnion (fun p => (range J).filter (fun i => m p ∣ r + 2*i))

theorem count_lost (r J : ℕ) (P : Finset ℕ) (m : ℕ → ℕ)
    (cop : ∀ p ∈ P, Nat.Coprime (m p) 2) :
    ((lost r J P m).card : ℝ) ≤ (J:ℝ) * (∑ p ∈ P, 1 / (m p : ℝ)) + P.card := by
  let G := fun p => (range J).filter (fun i => m p ∣ r + 2*i)
  have aux (p : ℕ) (hp : p ∈ P) : (G p).card ≤ J / m p + 1 := by
    apply Box90.countClass (r:=r) _ (filter_subset _ _) (cop p hp)
    intro i hi j hj
    exact (Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hi).2).trans
      (Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hj).2).symm
  have h1 : (lost r J P m).card ≤ ∑ p ∈ P, (J / m p + 1) :=
    (card_biUnion_le (s:=P) (t:=G)).trans (sum_le_sum aux)
  have h2 : ((lost r J P m).card : ℝ) ≤ ∑ p ∈ P, (((J / m p : ℕ):ℝ) + 1) := by
    exact_mod_cast h1
  refine h2.trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, mul_sum]
  apply add_le_add_left
  apply sum_le_sum
  intro p _
  rw [← mul_div_assoc, mul_one]
  exact Nat.cast_div_le

theorem count_factors (k : ℕ) : ∃ M : ℝ, ∀ {D : ℕ} {H : ℝ}, 0 < D →
    M ≤ H → (D:ℝ) ≤ H^k → 100 * (D.primeFactors.card : ℝ) ≤ H := by
  have log2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C := 200 * (k : ℝ) / Real.log 2
  refine ⟨max 1 (C^2), ?_⟩
  intro D H pos lo hi
  have hH : 0 < H := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans lo)
  have low : 2 ^ D.primeFactors.card ≤ D := by
    rw [←prod_const]
    exact (prod_le_prod (s:=D.primeFactors) (g:=fun p => p)
      (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)).trans
      (Nat.le_of_dvd pos (Nat.prod_primeFactors_dvd D))
  have low' : (2:ℝ)^D.primeFactors.card ≤ (D:ℝ) := by exact_mod_cast low
  have hlog := Real.log_le_log (by positivity) (low'.trans hi)
  rw [Real.log_pow, Real.log_pow] at hlog
  have sq := Real.sq_sqrt hH.le
  have lg : Real.log H ≤ 2 * Real.sqrt H := by
    have t := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hH)
    have eq := Real.log_pow (Real.sqrt H) 2
    rw [sq] at eq
    norm_num at eq
    linarith
  have ls : C ≤ Real.sqrt H := by
    have cs : C ^ 2 ≤ H := (le_max_right _ _).trans lo
    nlinarith [Real.sqrt_nonneg H]
  have lh : 200 * k ≤ Real.sqrt H * Real.log 2 := (div_le_iff₀ log2).mp ls
  apply le_of_mul_le_mul_right _ log2
  have endp := mul_le_mul_of_nonneg_right lh (Real.sqrt_nonneg H)
  rw [mul_right_comm (Real.sqrt H) (Real.log 2), ←pow_two, sq] at endp
  linarith [hlog.trans (mul_le_mul_of_nonneg_left lg (Nat.cast_nonneg k))]

theorem sieve_budget {J D L k : ℕ} {H : ℝ}
    (rate : 17280 ≤ k) (big : 480*2^k ≤ J)
    (width : 3 ≤ L) (scale : L ≤ 9*J)
    (len : H ≤ 3*(J:ℝ)) (factors : 100*(D.primeFactors.card:ℝ) ≤ H)
    (good : (∑ p ∈ D.primeFactors.filter (fun p => 3 ≤ p), 1/(p:ℝ)) ≤ 1/2)
    (r : ℕ) :
    H ≤ 100 * (((range J \ (lost r J (D.primeFactors.filter (fun p => 3 ≤ p)) id ∪
      lost r J ((range (L+1)).filter (fun p => Nat.Prime p ∧ 3 ≤ p)) (fun p => p^2))).card):ℝ) := by
  let A := D.primeFactors.filter (fun p => 3 ≤ p)
  let P := (range (L+1)).filter (fun p => Nat.Prime p ∧ 3 ≤ p)
  have hp (p : ℕ) (h : p ∈ P) : Nat.Prime p ∧ 3 ≤ p ∧ p ≤ L := by
    obtain ⟨hl,pr,ge⟩ := mem_filter.mp h
    exact ⟨pr,ge,Nat.le_of_lt_succ (mem_range.mp hl)⟩
  have three : 3 ∈ P := mem_filter.mpr ⟨mem_range.mpr (by omega),by decide,le_rfl⟩
  have small : 240 * (P.card : ℝ) ≤ J := by
    exact_mod_cast Box90.few P (fun p h => ⟨(hp p h).1,(hp p h).2.2⟩) scale rate big
  have w := Box90.sum_weight three hp
  have w' : ((∑ p ∈ P, Box90.weight p : ℚ):ℝ) ≤ ((17/72:ℚ):ℝ) := by exact_mod_cast w
  unfold Box90.weight at w'
  push_cast at w'
  have h1 := count_lost r J A id (fun p h =>
    Box90.cop2 (Nat.prime_of_mem_primeFactors (mem_filter.mp h).1) (mem_filter.mp h).2)
  have h2 := count_lost r J P (fun p => p^2) (fun p h =>
    (Box90.cop2 (hp p h).1 (hp p h).2.1).pow_left 2)
  simp only [id_eq] at h1
  simp only [Nat.cast_pow] at h2
  have e1 := h1.trans (add_le_add_left (mul_le_mul_of_nonneg_left good (Nat.cast_nonneg J)) _)
  have e2 := h2.trans (add_le_add_left (mul_le_mul_of_nonneg_left w' (Nat.cast_nonneg J)) _)
  let U := lost r J A id
  let V := lost r J P (fun p => p^2)
  have u : (J:ℝ) ≤ ((range J \ (U ∪ V)).card:ℝ) + (U.card + (V.card:ℝ)) := by
    have t := (card_le_card_sdiff_add_card (s:=range J) (t:=U ∪ V)).trans
      (Nat.add_le_add_left (card_union_le U V) _)
    rw [card_range] at t
    exact_mod_cast t
  have a : (A.card:ℝ) ≤ D.primeFactors.card := by exact_mod_cast card_filter_le _ _
  change H ≤ 100 * ((range J \ (U ∪ V)).card:ℝ)
  linarith only [len, factors, a, small, e1, e2, u, Nat.cast_nonneg (α:=ℝ) J]

#print axioms count_lost
#print axioms count_factors
#print axioms sieve_budget
end Qsmall91
