import Sieve90
open Finset
namespace Box90
set_option maxHeartbeats 2000000

def weight (p : ℕ) : ℚ := 1/(p:ℚ)^2

theorem tail (N : ℕ) : (∑ i ∈ range N, weight (2*i+7)) ≤ 1/12 := by
  let f := fun i : ℕ => (1:ℚ)/(4*(i:ℚ)+12)
  have aux : ∀ i ∈ range N, weight (2*i+7) ≤ f i - f (i+1) := by
    intro i _
    unfold weight f
    push_cast
    field_simp
    linarith
  refine (sum_le_sum aux).trans ?_
  rw [sum_range_sub']
  exact (sub_le_self _ (by unfold f; positivity)).trans (by norm_num [f])

theorem sum_weight {P : Finset ℕ} {M : ℕ} (tri : 3∈P)
    (hp : ∀ p∈P, Nat.Prime p ∧ 3≤p ∧ p≤M) :
    (∑ p ∈ P, weight p) ≤ 17/72 := by
  let a := fun i : ℕ => 2*i+5
  have sub : P.erase 3 ⊆ (range (M+1)).image a := by
    intro p h
    obtain ⟨hne,hm⟩ := mem_erase.mp h
    obtain ⟨pr,lo,hi⟩ := hp p hm
    have := pr.eq_two_or_odd
    exact mem_image.mpr ⟨p/2-2,mem_range.mpr (by omega),by unfold a;omega⟩
  have h1 := sum_le_sum_of_subset_of_nonneg (f:=weight) sub
    (fun i _ _ => by unfold weight; positivity)
  rw [sum_image (by intro i _ j _ h;unfold a at h;omega),sum_range_succ'] at h1
  have eq : (fun i => weight (a (i+1))) = (fun i => weight (2*i+7)) := by
    funext i;congr 1
  rw [eq] at h1
  rw [←sum_erase_add _ _ tri]
  have w5 : weight (a 0)=1/25 := by norm_num [a,weight]
  have w3 : weight 3=1/9 := by norm_num [weight]
  linarith [tail M]

theorem div_bound (J p : ℕ) (pp : 0<p) :
    ((J/p:ℕ):ℚ) ≤ (J:ℚ)/p := by
  rw [le_div_iff₀ (by exact_mod_cast pp : (0:ℚ)<p)]
  exact_mod_cast Nat.div_mul_le_self J p

theorem cap_bound {H U J p : ℕ} (hu : U≤3*H) (pp : 3≤p) :
    (cap H U J p:ℚ) ≤ (H:ℚ)*J*(5*weight p - if p=3 then 2/9 else 0)+5*H := by
  have h : (U:ℚ)≤3*H := by exact_mod_cast hu
  have u := div_bound U p (by omega)
  have j := div_bound J p (by omega)
  have u1 : ((U/p:ℕ):ℚ)≤3*H := (show ((U/p:ℕ):ℚ)≤U by exact_mod_cast Nat.div_le_self U p).trans h
  have w : ((U/p:ℕ):ℚ)*(J/p:ℕ) ≤ 3*H*J*weight p := by
    refine (mul_le_mul (u.trans (div_le_div_of_nonneg_right h (by positivity))) j
      (by positivity) (by positivity)).trans ?_
    unfold weight
    apply le_of_eq
    ring
  have j2 := div_bound J (p^2) (by positivity)
  push_cast at j2
  have j3 := mul_le_mul_of_nonneg_left j2 (by positivity : (0:ℚ)≤H)
  rw [show (H:ℚ)*((J:ℚ)/(p:ℚ)^2) = H*J*weight p by unfold weight;ring] at j3
  unfold cap
  by_cases hh : p=3
  · simp only [hh, ↓reduceIte]
    push_cast
    have e : weight p = 1/9 := by rw [hh]; norm_num [weight]
    rw [e,hh] at w
    rw [hh] at u1
    norm_num [weight]
    linarith
  · simp only [hh, ↓reduceIte]
    push_cast
    linarith

def count (S P : Finset ℕ) (r J : ℕ) := ∑ b ∈ S,
  ((range J) \ (P.biUnion fun p => bad p b r J)).card

theorem split_count (S P : Finset ℕ) (r J : ℕ) :
    count S P r J + excluded S P r J = S.card * J := by
  unfold count excluded
  rw [← sum_add_distrib]
  have e : ∀ b ∈ S, ((range J) \ (P.biUnion fun p => bad p b r J)).card +
      (P.biUnion fun p => bad p b r J).card = J := by
    intro b _
    rw [card_sdiff_add_card_eq_card,card_range]
    intro i h
    obtain ⟨p,_,hi⟩ := mem_biUnion.mp h
    exact (mem_filter.mp hi).1
  rw [sum_congr rfl e, sum_const,smul_eq_mul]

theorem box_count {U M r J : ℕ} (S P : Finset ℕ)
    (ok : ∀ b ∈ S, 0<b ∧ b≤2*U ∧ 2∣b) (hu : U≤3*S.card)
    (tri : 3∈P) (hp : ∀ p∈P, Nat.Prime p ∧ 3≤p ∧ p≤M)
    (small : 240*P.card≤J) :
    S.card * J ≤ 48 * count S P r J := by
  have w := sum_weight tri hp
  have h : (excluded S P r J:ℚ) ≤ ∑ p ∈ P, (cap S.card U J p:ℚ) := by
    rw [←Nat.cast_sum]
    exact_mod_cast finite_sieve (r:=r) (J:=J) S P ok (fun p e => ⟨(hp p e).1,(hp p e).2.1⟩)
  replace h := h.trans (sum_le_sum (fun p e => cap_bound hu (J:=J) (hp p e).2.1))
  rw [sum_add_distrib,←mul_sum,sum_sub_distrib,←mul_sum,sum_ite_eq',sum_const,nsmul_eq_mul] at h
  simp only [tri, ↓reduceIte] at h
  have hr : (240:ℚ)*P.card≤J := by exact_mod_cast small
  have q : (count S P r J:ℚ) + excluded S P r J = S.card*(J:ℚ) := by exact_mod_cast split_count S P r J
  have t := mul_le_mul_of_nonneg_left w (by positivity : (0:ℚ)≤S.card*(J:ℚ))
  have v := mul_le_mul_of_nonneg_left hr (by positivity : (0:ℚ)≤S.card)
  have done : (S.card:ℚ)*J ≤ 48*count S P r J := by linarith only [h,q,t,v]
  exact_mod_cast done

#print axioms sum_weight
#print axioms cap_bound
#print axioms box_count
end Box90
