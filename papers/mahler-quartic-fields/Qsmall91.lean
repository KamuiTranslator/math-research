import Qsmall91Count

/-! Mahler R3, §§4–5, S91 R1. Sieve in a moving real interval; for
the imaginary family the cutoff captures every possible square. -/
open Finset
namespace Qsmall91
set_option maxHeartbeats 1500000

theorem small_polynomial (k : ℕ) : ∃ M : ℝ, 2 ≤ M ∧
    ∀ {D : ℕ} {H X : ℝ}, 0 < D → 0 ≤ X → M ≤ H → (D:ℝ) ≤ H^k →
    (∑ p ∈ D.primeFactors.filter (fun p => 3 ≤ p), 1/(p:ℝ)) ≤ 1/2 →
    ∃ S : Finset ℕ, H ≤ 100 * (S.card:ℝ) ∧ ∀ q ∈ S,
      X < (q:ℝ) ∧ (q:ℝ) ≤ X+H ∧ Odd q ∧ Nat.Coprime q D ∧
      ∀ p : ℕ, p.Prime → (p:ℝ) ≤ H → ¬ p^2 ∣ q := by
  obtain ⟨M,hM⟩ := count_factors k
  obtain ⟨l,hl⟩ : ∃ l : ℕ, 17280 ≤ l := ⟨17280, le_rfl⟩
  refine ⟨max M (max 10 (2 * ((480*2^l:ℕ):ℝ))), ?_, ?_⟩
  · exact le_max_of_le_right (le_max_of_le_left (by norm_num))
  intro D H X hD hX hH hpoly good
  obtain ⟨lo, hi⟩ := max_le_iff.mp hH
  obtain ⟨ten, big⟩ := max_le_iff.mp hi
  have factors := hM hD lo hpoly
  let J := ⌊H/2⌋₊
  let L := ⌊H⌋₊
  let t := ⌊X⌋₊
  let r := Box90.odds t
  let A := D.primeFactors.filter (fun p => 3 ≤ p)
  let P := (range (L+1)).filter (fun p => Nat.Prime p ∧ 3 ≤ p)
  let I := range J \ (lost r J A id ∪ lost r J P (fun p => p^2))
  let f := fun i : ℕ => r + 2*i
  have two : 2*(J:ℝ) ≤ H := by
    have w : (J:ℝ) ≤ H/2 := Nat.floor_le (by linarith)
    linarith
  have len : H ≤ 3*(J:ℝ) := by
    have w : H/2 < (J:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have jbig : 480 * 2^l ≤ J := Nat.le_floor (by linarith)
  have width : 3 ≤ L := Nat.le_floor (by norm_num; linarith)
  have scale : L ≤ 9*J := by
    have u : (L:ℝ) ≤ H := Nat.floor_le (by linarith)
    have v : (L:ℝ) ≤ 9*(J:ℝ) := by linarith
    exact_mod_cast v
  have count : H ≤ 100*(I.card:ℝ) := sieve_budget hl jbig width scale len factors good r
  have inj : Function.Injective f := by
    intro i j eq
    unfold f at eq
    omega
  refine ⟨I.image f, by rwa [card_image_of_injective I inj], ?_⟩
  intro q hq
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
  obtain ⟨hi,havoid⟩ := mem_sdiff.mp hi
  obtain ⟨ha,hp⟩ := not_or.mp (fun h => havoid (mem_union.mpr h))
  have ij : i < J := mem_range.mp hi
  have left : t+1 ≤ f i := by unfold f r Box90.odds; omega
  have right : f i ≤ t+2*J := by unfold f r Box90.odds; omega
  have odd : (f i)%2 = 1 := by unfold f r Box90.odds; omega
  have odd_prime (p : ℕ) (pr : p.Prime) (dvd : p ∣ f i) : 3 ≤ p := by
    have := pr.two_le
    by_contra h
    obtain rfl : p = 2 := by omega
    exact absurd (Nat.dvd_iff_mod_eq_zero.mp dvd) (by omega)
  refine ⟨?_, ?_, Nat.odd_iff.mpr odd, ?_, ?_⟩
  · have a : X < (t:ℝ) + 1 := Nat.lt_floor_add_one _
    exact a.trans_le (by exact_mod_cast left)
  · have a : (t:ℝ) ≤ X := Nat.floor_le hX
    have b : (f i:ℝ) ≤ (t:ℝ) + 2*J := by exact_mod_cast right
    linarith
  · apply Nat.coprime_of_dvd
    intro p pr dvd d
    have pm : p ∈ A := mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨pr,d,hD.ne'⟩, odd_prime _ pr dvd⟩
    exact ha (mem_biUnion.mpr ⟨p,pm,mem_filter.mpr ⟨hi,dvd⟩⟩)
  · intro p pr le dvd
    have pd := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) dvd
    have pm : p ∈ P := mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor le)),pr,odd_prime _ pr pd⟩
    exact hp (mem_biUnion.mpr ⟨p,pm,mem_filter.mpr ⟨hi,dvd⟩⟩)

theorem small : ∃ M : ℝ, ∀ {D : ℕ} {H X : ℝ}, 0 < D → 0 ≤ X → M ≤ H →
    (D:ℝ) ≤ H^4 →
    (∑ p ∈ D.primeFactors.filter (fun p => 3 ≤ p), 1/(p:ℝ)) ≤ 1/2 →
    ∃ S : Finset ℕ, H ≤ 100 * (S.card:ℝ) ∧ ∀ q ∈ S,
      X < (q:ℝ) ∧ (q:ℝ) ≤ X+H ∧ Odd q ∧ Nat.Coprime q D ∧
      ∀ p : ℕ, p.Prime → (p:ℝ) ≤ H → ¬ p^2 ∣ q := by
  obtain ⟨M,_,ok⟩ := small_polynomial 4
  exact ⟨M,ok⟩

theorem imaginary (k : ℕ) : ∃ M : ℝ, ∀ {D : ℕ} {H : ℝ}, 0 < D → M ≤ H →
    (D:ℝ) ≤ H^k →
    (∑ p ∈ D.primeFactors.filter (fun p => 3 ≤ p), 1/(p:ℝ)) ≤ 1/2 →
    ∃ S : Finset ℕ, H ≤ 100 * (S.card:ℝ) ∧ ∀ q ∈ S,
      H < (q:ℝ) ∧ (q:ℝ) ≤ 2*H ∧ Odd q ∧ Nat.Coprime q D ∧ Box90.free q := by
  obtain ⟨M,two,ok⟩ := small_polynomial k
  refine ⟨M, ?_⟩
  intro D H pos lo poly good
  have hH : 2 ≤ H := two.trans lo
  obtain ⟨S,card,mem⟩ := ok pos (show 0 ≤ H by linarith) lo poly good
  refine ⟨S,card,?_⟩
  intro q hq
  obtain ⟨ql,qu,odd,cop,no⟩ := mem q hq
  refine ⟨ql,by linarith,odd,cop,?_⟩
  intro d hd
  by_contra ne
  obtain ⟨p,pr,hp⟩ := Nat.exists_prime_and_dvd ne
  have pp := dvd_trans (pow_dvd_pow_of_dvd hp 2) hd
  have qp : 0 < q := by exact_mod_cast (show (0:ℝ) < q by linarith)
  have sq : (p:ℝ)^2 ≤ q := by exact_mod_cast Nat.le_of_dvd qp pp
  apply no p pr _ pp
  by_contra! lt
  nlinarith

theorem endpoint (D : ℕ) : Odd (1:ℕ) ∧ Nat.Coprime 1 D ∧ Box90.free 1 := by
  refine ⟨by decide, by simp, ?_⟩
  intro d hd
  exact Nat.eq_one_of_dvd_one (dvd_trans (dvd_pow_self d (by decide : 2 ≠ 0)) hd)

#print axioms small_polynomial
#print axioms small
#print axioms imaginary
#print axioms endpoint
end Qsmall91
