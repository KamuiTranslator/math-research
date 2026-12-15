import Uniform90
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! S91 R1, paper R3 §4, Lemma 6. We sieve only even B and truncate
    the reciprocal sum at 3Y. At most one distinct larger prime divides
    B²+1. This allows both error terms to use the elementary Prime90 bound. -/

namespace GoodB91
open Finset Box90
noncomputable section
set_option maxHeartbeats 2000000

private def ps (Y : ℕ) := (tests Y).erase 3

private theorem ps_spec {Y p : ℕ} :
    p ∈ ps Y ↔ p.Prime ∧ 5 ≤ p ∧ p ≤ 3*Y := by
  simp only [ps, mem_erase, tests, mem_filter, mem_range]
  constructor
  · rintro ⟨hne, hi, pr, lo⟩
    have := pr.eq_two_or_odd
    exact ⟨pr, by omega, by omega⟩
  · rintro ⟨pr, lo, hi⟩
    exact ⟨by omega, by omega, pr, by omega⟩

private theorem ps_mass {Y : ℕ} (hy : 1 ≤ Y) :
    (∑ p ∈ ps Y, 1/(p:ℝ)^2) ≤ 1/8 := by
  have tri : 3 ∈ tests Y := mem_filter.mpr
    ⟨mem_range.mpr (by omega), by decide, le_rfl⟩
  have t := sum_weight (M := 3*Y) tri (fun p h => by
    obtain ⟨hi,pr,lo⟩ := mem_filter.mp h
    exact ⟨pr,lo,Nat.le_of_lt_succ (mem_range.mp hi)⟩)
  rw [←sum_erase_add _ _ tri] at t
  have w : weight 3 = 1/9 := by norm_num [weight]
  have q : (∑ p ∈ ps Y, weight p) ≤ 1/8 := by unfold ps; linarith
  have r : ((∑ p ∈ ps Y, weight p : ℚ) : ℝ) ≤ ((1/8 : ℚ) : ℝ) := by exact_mod_cast q
  unfold weight at r
  push_cast at r
  exact r

private theorem no3 (x : ℕ) : ¬ 3 ∣ 1^2 + x^2 := by
  intro h
  have a := Nat.dvd_iff_mod_eq_zero.mp h
  rw [Nat.add_mod, Nat.pow_mod x] at a
  have z : x%3=0 ∨ x%3=1 ∨ x%3=2 := by omega
  rcases z with z|z|z <;> rw [z] at a <;> norm_num at a

private theorem rootAux {p x y : ℕ} (pr : p.Prime)
    (h : p ∣ 1^2+x^2) (k : p ∣ 1^2+y^2) (le : x ≤ y) :
    x ≡ y [MOD p] ∨ p ∣ x+y := by
  have d := Nat.dvd_sub k h
  have sub : 1^2+y^2-(1^2+x^2)=(y-x)*(x+y) := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [add_tsub_cancel_left]
    apply Nat.sub_eq_of_eq_add
    ring
  rw [sub] at d
  exact (pr.dvd_mul.mp d).imp_left (Nat.modEq_iff_dvd' le).mpr

private theorem root {p x y : ℕ} (pr : p.Prime)
    (h : p ∣ 1^2+x^2) (k : p ∣ 1^2+y^2) :
    x ≡ y [MOD p] ∨ p ∣ x+y := by
  rcases le_total x y with le|le
  · exact rootAux pr h k le
  · exact (rootAux pr k h le).imp Nat.ModEq.symm (by rw [add_comm y]; exact id)

private def hits (p r J : ℕ) := (range J).filter (fun i => p ∣ 1^2+(r+2*i)^2)

private theorem hit_bound {p r J : ℕ} (pr : p.Prime) (lo : 3 ≤ p) :
    (hits p r J).card ≤ 2*(J/p+1) := by
  by_cases e : (hits p r J).Nonempty
  · obtain ⟨i,hi⟩ := e
    let a := fun j => r+2*i ≡ r+2*j [MOD p]
    let b := fun j => p ∣ r+2*i+(r+2*j)
    let S := hits p r J
    have u : S ⊆ S.filter a ∪ S.filter b := by
      intro j hj
      have t := root pr (mem_filter.mp hi).2 (mem_filter.mp hj).2
      exact mem_union.mpr (t.imp (fun h => mem_filter.mpr ⟨hj,h⟩) (fun h => mem_filter.mpr ⟨hj,h⟩))
    have co := cop2 pr lo
    have sub : S ⊆ range J := filter_subset _ _
    have ca := countClass (r:=r) (S.filter a) (Subset.trans (filter_subset _ _) sub) co
      (fun j hj k hk => (Nat.ModEq.symm (mem_filter.mp hj).2).trans (mem_filter.mp hk).2)
    have cb := countClass (r:=r) (S.filter b) (Subset.trans (filter_subset _ _) sub) co
      (fun j hj k hk => Nat.ModEq.add_left_cancel' (r+2*i)
        ((Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hj).2).trans
        (Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hk).2).symm))
    exact (card_le_card u).trans ((card_union_le _ _).trans (by omega))
  · rw [not_nonempty_iff_eq_empty.mp e,card_empty]; omega

private theorem div_le (J p : ℕ) (pp : 0 < p) :
    ((J/p:ℕ):ℝ) ≤ (J:ℝ)/p := by
  rw [le_div_iff₀ (by exact_mod_cast pp : (0:ℝ)<p)]
  exact_mod_cast Nat.div_mul_le_self J p

private def sqBad (Y r J : ℕ) := (ps Y).biUnion fun p => bad p 1 r J

private theorem sq_bound (Y r J : ℕ) (hy : 1 ≤ Y) :
    ((sqBad Y r J).card : ℝ) ≤ (J:ℝ)/4 + 2*(ps Y).card := by
  have h : ((sqBad Y r J).card : ℝ) ≤ ∑ p ∈ ps Y, ((bad p 1 r J).card : ℝ) := by
    rw [←Nat.cast_sum]
    exact_mod_cast (card_biUnion_le (s := ps Y) (t := fun p => bad p 1 r J))
  have bound (p : ℕ) (hp : p ∈ ps Y) :
      ((bad p 1 r J).card : ℝ) ≤ 2*(J:ℝ)*(1/(p:ℝ)^2) + 2 := by
    obtain ⟨pr,lo,_⟩ := ps_spec.mp hp
    have a := regular (J:=J) (r:=r) (B:=1) pr (by omega) (by simpa using pr.ne_one)
    rw [ite_eq_right (by omega : p ≠ 3)] at a
    have b : ((bad p 1 r J).card : ℝ) ≤ 2*(((J/p^2:ℕ):ℝ)+1) := by exact_mod_cast a
    have d := div_le J (p^2) (by positivity)
    push_cast at d
    rw [show 2*(J:ℝ)*(1/(p:ℝ)^2) = 2*((J:ℝ)/(p:ℝ)^2) by ring]
    linarith
  replace h := h.trans (sum_le_sum bound)
  rw [sum_add_distrib, ←mul_sum, sum_const, nsmul_eq_mul] at h
  linarith only [h,mul_le_mul_of_nonneg_left (ps_mass hy) (by positivity : (0:ℝ) ≤ 2*J)]

private def cost (Y b : ℕ) : ℝ :=
  ∑ p ∈ ps Y, if p ∣ 1^2+b^2 then 1/(p:ℝ) else 0

private theorem cost_bound (Y r J : ℕ) (hy : 1 ≤ Y) :
    (∑ i ∈ range J, cost Y (r+2*i)) ≤ (J:ℝ)/4 + 2*(ps Y).card := by
  have bound (p : ℕ) (hp : p ∈ ps Y) :
      (∑ i ∈ range J, if p ∣ 1^2+(r+2*i)^2 then 1/(p:ℝ) else 0) ≤
        2*(J:ℝ)*(1/(p:ℝ)^2) + 2 := by
    obtain ⟨pr,lo,_⟩ := ps_spec.mp hp
    rw [←sum_filter, sum_const, nsmul_eq_mul]
    have b : ((hits p r J).card : ℝ) ≤ 2*(((J/p:ℕ):ℝ)+1) := by
      exact_mod_cast hit_bound (J:=J) (r:=r) pr (by omega)
    have d := div_le J p (by omega)
    have t : 1/(p:ℝ) ≤ 1 := by
      rw [div_le_iff₀ (by positivity : (0:ℝ)<p),one_mul]
      exact_mod_cast (by omega : 1≤p)
    refine (mul_le_mul_of_nonneg_right (b.trans (show 2*(((J/p:ℕ):ℝ)+1) ≤
      2*((J:ℝ)/p+1) by linarith)) (by positivity : 0 ≤ 1/(p:ℝ))).trans ?_
    rw [show 2*((J:ℝ)/p+1)*(1/p)=2*J*(1/(p:ℝ)^2)+2*(1/(p:ℝ)) by ring]
    linarith
  unfold cost
  rw [sum_comm]
  have h := sum_le_sum bound
  rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul] at h
  linarith only [h,mul_le_mul_of_nonneg_left (ps_mass hy) (by positivity : (0:ℝ) ≤ 2*J)]

private def high (Y r J : ℕ) := (range J).filter fun i => 2/5 < cost Y (r+2*i)
private def good (Y r J : ℕ) := range J \ (sqBad Y r J ∪ high Y r J)

private theorem retained (Y r J : ℕ) (hy : 1 ≤ Y) (fewP : 240*(ps Y).card ≤ J) :
    J ≤ 16 * (good Y r J).card := by
  have sub : high Y r J ⊆ range J := filter_subset _ _
  have c : ((high Y r J).card:ℝ)*(2/5) ≤ (J:ℝ)/4 + 2*(ps Y).card := by
    rw [←nsmul_eq_mul, ←sum_const]
    refine (sum_le_sum (s := high Y r J) (g := fun i => cost Y (r+2*i))
      (fun i hi => le_of_lt (mem_filter.mp hi).2)).trans ?_
    refine (sum_le_sum_of_subset_of_nonneg sub ?_).trans (cost_bound Y r J hy)
    intro i _ _
    unfold cost
    exact sum_nonneg fun p _ => by split <;> positivity
  have sub' : sqBad Y r J ∪ high Y r J ⊆ range J := by
    intro i hi
    rcases mem_union.mp hi with h|h
    · obtain ⟨p,_,h⟩ := mem_biUnion.mp h
      exact (mem_filter.mp h).1
    · exact sub h
  have d : J ≤ (good Y r J).card + ((sqBad Y r J).card + (high Y r J).card) := by
    have e := card_sdiff_add_card_eq_card sub'
    rw [card_range] at e
    unfold good
    exact e.ge.trans (Nat.add_le_add_left (card_union_le _ _) _)
  have d' : (J:ℝ) ≤ ((good Y r J).card:ℝ) + ((sqBad Y r J).card + ((high Y r J).card:ℝ)) := by
    exact_mod_cast d
  have f : 240*((ps Y).card:ℝ) ≤ J := by exact_mod_cast fewP
  have h : (J:ℝ) ≤ 16*((good Y r J).card:ℝ) := by
    linarith only [c, d', f, sq_bound Y r J hy, Nat.cast_nonneg (α:=ℝ) J]
  exact_mod_cast h

private theorem free_of_keep {Y r J i : ℕ} (hy : 1 ≤ Y) (hi : i ∈ good Y r J)
    (lo : r+2*i ≤ 2*Y) (ev : 2 ∣ r+2*i) : free ((r+2*i)^2+1) := by
  intro d hd
  by_contra q
  obtain ⟨p,pr,hp⟩ := Nat.exists_prime_and_dvd q
  have hpp := dvd_trans (pow_dvd_pow_of_dvd hp 2) hd
  have t : (r+2*i)^2+1 ≤ (3*Y)^2 := by
    nlinarith [Nat.pow_le_pow_left lo 2]
  have ps' : p≤3*Y := (Nat.pow_le_pow_iff_left (n:=2) (by decide)).mp
    ((Nat.le_of_dvd (by positivity) hpp).trans t)
  have lo' : 3 ≤ p := by
    have l := pr.two_le
    by_contra h
    have e : p=2 := by omega
    subst p
    have wd := Nat.dvd_iff_mod_eq_zero.mp (dvd_trans (by decide : 2∣(2:ℕ)^2) hpp)
    rw [Nat.add_mod,Nat.pow_mod,Nat.dvd_iff_mod_eq_zero.mp ev] at wd
    norm_num at wd
  rw [add_comm, ←one_pow 2] at hpp
  have h3 : p ≠ 3 := by
    rintro rfl
    exact no3 _ (dvd_trans (by decide : 3∣(3:ℕ)^2) hpp)
  have hp' : p ∈ ps Y := ps_spec.mpr ⟨pr, by have := pr.eq_two_or_odd; omega, ps'⟩
  obtain ⟨hj, hn⟩ := mem_sdiff.mp hi
  exact hn (mem_union.mpr (Or.inl (mem_biUnion.mpr ⟨p,hp',mem_filter.mpr ⟨hj,hpp⟩⟩)))

private theorem tail_bound {Y b : ℕ} (hy : 10 ≤ Y) (hb : b ≤ 2*Y) :
    (∑ p ∈ (b^2+1).primeFactors.filter (fun p : ℕ => 3*Y < p), 1/(Nat.cast p : ℝ)) ≤ 1/10 := by
  let S := (b^2+1).primeFactors.filter (fun p : ℕ => 3*Y < p)
  have h (p : ℕ) (hp : p ∈ S) : p.Prime ∧ p ∣ b^2+1 ∧ 3*Y < p := by
    obtain ⟨a,c⟩ := mem_filter.mp hp
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp a
    exact ⟨pr,d,c⟩
  have n : S.card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro p hp q hq
    obtain ⟨pr,pd,pl⟩ := h p hp
    obtain ⟨qr,qd,ql⟩ := h q hq
    by_contra ne
    have cp := pr.coprime_iff_not_dvd.mpr (fun d => ne ((Nat.prime_dvd_prime_iff_eq pr qr).mp d))
    have a := Nat.le_of_dvd (by positivity) (cp.mul_dvd_of_dvd_of_dvd pd qd)
    nlinarith [Nat.pow_le_pow_left hb 2, Nat.mul_le_mul pl.le ql.le]
  have c : (S.card:ℝ) ≤ 1 := by exact_mod_cast n
  have t (p : ℕ) (hp : p ∈ S) : 1/(p:ℝ) ≤ 1/10 := by
    apply one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 10)
    exact_mod_cast (by have := (h p hp).2.2; omega : 10 ≤ p)
  refine (sum_le_sum t).trans ?_
  rw [sum_const, nsmul_eq_mul]
  linarith

private theorem recip_of_keep {Y r J i : ℕ} (hy : 10 ≤ Y) (hi : i ∈ good Y r J)
    (hb : r+2*i ≤ 2*Y) :
    (∑ p ∈ ((r+2*i)^2+1).primeFactors.filter (fun p : ℕ => 3 ≤ p), 1/(Nat.cast p : ℝ)) ≤ 1/2 := by
  let b := r+2*i
  let S := (b^2+1).primeFactors.filter (fun p : ℕ => 3 ≤ p)
  have sub : S.filter (fun p : ℕ => p ≤ 3*Y) ⊆ (ps Y).filter (fun p : ℕ => p ∣ 1^2+b^2) := by
    intro p hp
    obtain ⟨hp,le⟩ := mem_filter.mp hp
    obtain ⟨a,lo⟩ := mem_filter.mp hp
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp a
    have t : p ∣ 1^2+b^2 := by simpa only [one_pow,add_comm (1:ℕ)] using d
    have ne : p ≠ 3 := by rintro rfl; exact no3 _ t
    exact mem_filter.mpr ⟨ps_spec.mpr ⟨pr, by have := pr.eq_two_or_odd; omega, le⟩,t⟩
  have sub' : S.filter (fun p : ℕ => ¬p ≤ 3*Y) ⊆
      (b^2+1).primeFactors.filter (fun p : ℕ => 3*Y < p) := by
    intro p hp
    obtain ⟨hp,n⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1,lt_of_not_ge n⟩
  have t : (∑ p ∈ S with p ≤ 3*Y, 1/(p:ℝ)) ≤ cost Y b := by
    unfold cost
    rw [←sum_filter]
    exact sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
  have u := (sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => 1/(p:ℝ)) sub'
    (by intros; positivity)).trans (tail_bound hy hb)
  have c : cost Y b ≤ 2/5 := by
    obtain ⟨a,n⟩ := mem_sdiff.mp hi
    exact le_of_not_gt fun h => n (mem_union.mpr (Or.inr (mem_filter.mpr ⟨a,h⟩)))
  change (∑ p ∈ S, 1/(p:ℝ)) ≤ 1/2
  rw [←sum_filter_add_sum_filter_not S (fun p => p ≤ 3*Y)]
  linarith only [c,t,u]

/-- Lemma 6, including the endpoint Y = 1. -/
theorem many : ∃ N : ℕ, ∀ Y : ℕ, Y = 1 ∨ N ≤ Y →
    ∃ S : Finset ℕ, Y ≤ 48 * S.card ∧ ∀ b ∈ S, Y ≤ b ∧ b ≤ 2*Y ∧
      Box90.free (b^2+1) ∧
      (∑ p ∈ (b^2+1).primeFactors.filter (fun p : ℕ => 3 ≤ p), 1/(Nat.cast p : ℝ)) ≤ 1/2 := by
  suffices h : ∀ k : ℕ, 17280 ≤ k → ∀ Y : ℕ, Y = 1 ∨ 10 + 960*2^k ≤ Y →
      ∃ S : Finset ℕ, Y ≤ 48 * S.card ∧ ∀ b ∈ S, Y ≤ b ∧ b ≤ 2*Y ∧
      Box90.free (b^2+1) ∧
      (∑ p ∈ (b^2+1).primeFactors.filter (fun p : ℕ => 3 ≤ p), 1/(Nat.cast p : ℝ)) ≤ 1/2 from
    ⟨_, h 17280 le_rfl⟩
  intro k hk Y hy
  rcases hy with rfl|hy
  · refine ⟨{1}, by simp, ?_⟩
    intro b hb
    obtain rfl := mem_singleton.mp hb
    refine ⟨le_rfl, by decide, ?_, ?_⟩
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
  · let r := Y+Y%2
    let J := Y/2
    have ys : 10 ≤ Y := by omega
    have f : 240*(ps Y).card ≤ J := few (k:=k) (M:=3*Y) (ps Y)
      (fun p hp => ⟨(ps_spec.mp hp).1,(ps_spec.mp hp).2.2⟩)
      (by unfold J;omega) hk (by unfold J;omega)
    have c := retained Y r J (by omega) f
    refine ⟨(good Y r J).image (fun i => r+2*i),?_,?_⟩
    · rw [card_image_of_injective]
      · have : Y ≤ 3*J := by unfold J;omega
        omega
      · intro i j h; dsimp at h;omega
    · intro b hb
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
      have lt : i < Y/2 := mem_range.mp (mem_sdiff.mp hi).1
      have le : r+2*i ≤ 2*Y := by unfold r;omega
      exact ⟨by unfold r;omega,le,free_of_keep (by omega) hi le (by unfold r;omega),
        recip_of_keep ys hi le⟩

#print axioms many
end
end GoodB91
