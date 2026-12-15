import Mass90
open Finset
namespace Box90
set_option maxHeartbeats 2000000

private theorem prime_prod {N : ℕ} (P : Finset ℕ)
    (h : ∀ p ∈ P, Nat.Prime p ∧ p∣N) : (∏ p ∈ P, p) ∣ N := by
  induction P using Finset.induction_on generalizing N with
  | empty => simp
  | @insert p P hne ih =>
    obtain ⟨pr, d, rfl⟩ := h p (mem_insert_self p P)
    rw [prod_insert hne]
    apply Nat.mul_dvd_mul_left
    apply ih
    intro q hq
    obtain ⟨qr,div⟩ := h q (mem_insert_of_mem hq)
    exact ⟨qr,(qr.dvd_mul.mp div).resolve_left (by
      rw [Nat.prime_dvd_prime_iff_eq qr pr]; exact fun e => hne (e ▸ hq))⟩

private theorem nofac {p : ℕ} (pr : Nat.Prime p) (k : ℕ) (hk : k<p) :
    ¬p∣ k.factorial := by
  induction k with
  | zero => simpa using pr.ne_one
  | succ k ih =>
    rw [Nat.factorial_succ,pr.dvd_mul]
    exact fun h => (ih (by omega)) (h.resolve_left fun h => Nat.not_le.mpr hk
      (Nat.le_of_dvd (Nat.succ_pos k) h))

theorem cheb (M : ℕ) (P : Finset ℕ)
    (hp : ∀ p∈P, Nat.Prime p ∧ p≤M) : (∏ p ∈ P,p) ≤ 2^(4*M) := by
  induction M using Nat.strong_induction_on generalizing P with
  | h M ih =>
    by_cases ht : M≤1
    · have e : P = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro p h
        have := (hp p h).1.two_le
        have := (hp p h).2
        omega
      rw [e,prod_empty]
      exact Nat.one_le_pow _ _ (by decide)
    let k := (M+1)/2
    have kl : k<M := by unfold k;omega
    have l := ih k kl (P.filter (·≤k)) (fun p h =>
        ⟨(hp p (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩)
    have d : (∏ p ∈ P with ¬p≤k,p) ∣ M.choose k := by
      apply prime_prod
      intro p h
      obtain ⟨h1,h2⟩ := mem_filter.mp h
      obtain ⟨pr,le⟩ := hp p h1
      have t := Nat.dvd_factorial pr.pos le
      rw [←Nat.choose_mul_factorial_mul_factorial kl.le] at t
      exact ⟨pr, (pr.dvd_mul.mp ((pr.dvd_mul.mp t).resolve_right
        (nofac pr (M-k) (by unfold k at *;omega)))).resolve_right (nofac pr k (by omega))⟩
    have u := (Nat.le_of_dvd (Nat.choose_pos kl.le) d).trans (Nat.choose_le_two_pow M k)
    rw [←prod_filter_mul_prod_filter_not P (·≤k)]
    refine (Nat.mul_le_mul l u).trans ?_
    rw [←pow_add]
    apply Nat.pow_le_pow_right (by decide : 0<2)
    unfold k;omega

theorem few {M J k : ℕ} (P : Finset ℕ)
    (hp : ∀ p∈P, Nat.Prime p ∧ p≤M) (width : M≤9*J)
    (rate : 17280≤k) (big : 480*2^k≤J) : 240*P.card≤J := by
  let S := P.filter (·<2^k)
  let T := P.filter (fun p => ¬p<2^k)
  have l : S.card≤2^k := by
    rw [←card_range (2^k)] -- only the RHS
    exact card_le_card (fun _ h => mem_range.mpr (mem_filter.mp h).2)
  have u : (2^k)^T.card ≤ 2^(4*M) := by
    rw [←prod_const]
    exact (prod_le_prod (s:=T) (g:=fun x => x) (fun p h => Nat.le_of_not_lt (mem_filter.mp h).2)).trans
      (cheb M T (fun p h => hp p (mem_filter.mp h).1))
  rw [←pow_mul,Nat.pow_le_pow_iff_right (by decide : 1<2)] at u
  have q := (Nat.mul_le_mul_right T.card rate).trans u
  have r : S.card + T.card = P.card := card_filter_add_card_filter_not _
  omega

#print axioms cheb
#print axioms few
end Box90
