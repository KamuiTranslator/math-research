import Uniform90

/- KAMUI-MAHLER-FULL-20261215-S91-R1
   R3 §6, Lemma 8. Small prime sieve for the two-offset rectangle.
   Uses the S90 interval-class estimate and the finite Chebyshev bound. -/
open Finset
namespace Bi91
open Box90
set_option maxHeartbeats 2000000

private def primesTo (M : ℕ) : Finset ℕ :=
  (range (M+1)).filter fun p => p.Prime ∧ 3 ≤ p

private theorem in_primes {M p : ℕ} : p ∈ primesTo M ↔ p.Prime ∧ 3 ≤ p ∧ p ≤ M := by
  simp only [primesTo, mem_filter, mem_range, Nat.lt_succ_iff]
  exact ⟨fun ⟨a,b,c⟩ => ⟨b,c,a⟩,fun ⟨a,b,c⟩ => ⟨c,a,b⟩⟩

private theorem few_large {k t : ℕ} (rate : 3840000000 ≤ k) (big : 960*2^k ≤ t) :
    240*(primesTo (1000000*t)).card ≤ t/2 := by
  let P := primesTo (1000000*t)
  let S := P.filter (·<2^k)
  let T := P.filter (fun p => ¬p<2^k)
  have l : S.card ≤ 2^k := by
    rw [← card_range (2^k)]
    exact card_le_card fun _ h => mem_range.mpr (mem_filter.mp h).2
  have u : (2^k)^T.card ≤ 2^(4*(1000000*t)) := by
    rw [← prod_const]
    refine (prod_le_prod (s:=T) (g:=fun x => x)
      (fun p h => Nat.le_of_not_lt (mem_filter.mp h).2)).trans ?_
    apply cheb
    intro p h
    obtain ⟨pr,_,hi⟩ := in_primes.mp (mem_filter.mp h).1
    exact ⟨pr,hi⟩
  rw [← pow_mul,Nat.pow_le_pow_iff_right (by decide : 1<2)] at u
  have q := (Nat.mul_le_mul_right T.card rate).trans u
  have r : S.card + T.card = P.card := card_filter_add_card_filter_not _
  change 240*P.card ≤ t/2
  omega

private def sift (P : Finset ℕ) (J : ℕ) (b : ℕ → Finset ℕ) :=
  range J \ P.biUnion b

private theorem sift_bound {P : Finset ℕ} {M J k : ℕ} {b : ℕ → Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ 3 ≤ p ∧ p ≤ M)
    (bound : ∀ p ∈ P, (b p).card ≤ k * (J/p^2+1)) :
    (J:ℚ) ≤ (sift P J b).card + (k:ℚ) * (J * (17/72:ℚ) + P.card) := by
  have w : (∑ p ∈ P, weight p) ≤ 17/72 := by
    refine (sum_le_sum_of_subset_of_nonneg (f:=weight) (subset_insert 3 P)
      (fun i _ _ => by unfold weight; positivity)).trans ?_
    apply sum_weight (M:=M+3) (mem_insert_self _ _)
    intro p h
    rcases mem_insert.mp h with rfl|h
    · exact ⟨by decide,le_rfl,by omega⟩
    obtain ⟨pr,lo,hi⟩ := hp _ h
    exact ⟨pr,lo,by omega⟩
  have ub (p : ℕ) (h : p ∈ P) :
      ((b p).card:ℚ) ≤ (k:ℚ) * (J * weight p + 1) := by
    refine (show ((b p).card:ℚ) ≤ ((k*(J/p^2+1):ℕ):ℚ) by exact_mod_cast bound p h).trans ?_
    have lo := (hp p h).2.1
    have j := div_bound J (p^2) (by positivity)
    push_cast at j ⊢
    rw [show (J:ℚ) * weight p = (J:ℚ) / (p:ℚ)^2 by unfold weight; ring]
    exact mul_le_mul_of_nonneg_left (add_le_add_left j _) (by positivity)
  have h : ((P.biUnion b).card:ℚ) ≤ ∑ p ∈ P, ((b p).card:ℚ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast (card_biUnion_le (s:=P) (t:=b))
  replace h := h.trans (sum_le_sum ub)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one] at h
  have e : J ≤ (sift P J b).card + (P.biUnion b).card := by
    conv_lhs => rw [← card_range J]
    exact (card_le_card (show range J ⊆ sift P J b ∪ P.biUnion b by
      intro i hi
      by_cases u : i ∈ P.biUnion b
      · exact mem_union_right _ u
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,u⟩))).trans (card_union_le _ _)
  refine (show (J:ℚ) ≤ (sift P J b).card + ((P.biUnion b).card:ℚ) by exact_mod_cast e).trans ?_
  have z := mul_le_mul_of_nonneg_left w (by positivity : (0:ℚ) ≤ (k:ℚ)*J)
  linarith only [h,z]

private theorem ample {P : Finset ℕ} {M J : ℕ} {b : ℕ → Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ 3 ≤ p ∧ p ≤ M)
    (fewP : 240*P.card ≤ J)
    (bound : ∀ p ∈ P, (b p).card ≤ 4 * (J/p^2+1)) :
    J ≤ 30 * (sift P J b).card := by
  have a := sift_bound hp bound
  have q : (240:ℚ)*P.card ≤ J := by exact_mod_cast fewP
  have w : (J:ℚ) ≤ 30 * (sift P J b).card := by linarith only [a,q,Nat.cast_nonneg (α:=ℚ) J]
  exact_mod_cast w

private def smallP (L : ℕ) := (primesTo (2*L)).filter fun p => p^2 ≤ 2*L

private theorem few_small (L : ℕ) : 2*(smallP L).card ≤ L/2 := by
  have h : (smallP L).card ≤ L/4 := by
    rw [← card_range (L/4)]
    apply card_le_card_of_injOn (fun p => p/2-1)
    · intro p h
      obtain ⟨a,b⟩ := mem_filter.mp h
      obtain ⟨pr,lo,_⟩ := in_primes.mp a
      have t : 4*p ≤ 2*L+4 := by nlinarith
      have := pr.eq_two_or_odd
      exact mem_range.mpr (by change p/2-1<L/4; omega)
    · intro p h q g e
      obtain ⟨pr,lo,_⟩ := in_primes.mp (mem_filter.mp h).1
      obtain ⟨qr,lo',_⟩ := in_primes.mp (mem_filter.mp g).1
      have hp := pr.eq_two_or_odd
      have hq := qr.eq_two_or_odd
      change p/2-1=q/2-1 at e
      omega
  omega

private def basic (r J p : ℕ) := (range J).filter fun i => p^2 ∣ r+2*i

private theorem basic_bound {p : ℕ} (pr : p.Prime) (po : 3 ≤ p) (r J : ℕ) :
    (basic r J p).card ≤ J/p^2+1 := by
  apply countClass (r:=r) _ (filter_subset _ _) ((cop2 pr po).pow_left 2)
  intro i hi j hj
  exact (Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hi).2).trans
    (Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hj).2).symm

private theorem basic_free {L l : ℕ} (lo : L<l) (hi : l≤2*L) (odd : l%2=1)
    (ok : ∀ p ∈ smallP L, ¬ p^2 ∣ l) : free l := by
  intro d hd
  by_contra q
  obtain ⟨p,pr,hp⟩ := Nat.exists_prime_and_dvd q
  have ds := dvd_trans (pow_dvd_pow_of_dvd hp 2) hd
  have d' := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) ds
  have pos := Nat.zero_lt_of_lt lo
  have h3 : 3 ≤ p := by
    have := pr.two_le
    have ne : p ≠ 2 := by
      intro he
      subst p
      have := Nat.dvd_iff_mod_eq_zero.mp d'
      omega
    omega
  exact ok p (mem_filter.mpr ⟨in_primes.mpr ⟨pr,h3,(Nat.le_of_dvd pos d').trans hi⟩,
    (Nat.le_of_dvd pos ds).trans hi⟩) ds

private def oddFree (L : ℕ) :=
  (sift (smallP L) (L/2) (basic (odds L) (L/2))).image fun i => odds L+2*i

private theorem oddFree_card (L : ℕ) (hl : 3≤L) : L ≤ 12*(oddFree L).card := by
  have u := sift_bound (P:=smallP L) (M:=2*L) (J:=L/2) (k:=1)
    (b:=basic (odds L) (L/2))
    (fun p h => in_primes.mp (mem_filter.mp h).1)
    (fun p h => by
      obtain ⟨pr,po,_⟩ := in_primes.mp (mem_filter.mp h).1
      rw [one_mul]
      exact basic_bound pr po _ _)
  have f : (2:ℚ)*(smallP L).card ≤ ((L/2:ℕ):ℚ) := by exact_mod_cast few_small L
  have w : ((L/2:ℕ):ℚ) ≤ 4 * (sift (smallP L) (L/2) (basic (odds L) (L/2))).card := by
    linarith only [u,f,Nat.cast_nonneg (α:=ℚ) (L/2)]
  have q : L/2 ≤ 4 * (sift (smallP L) (L/2) (basic (odds L) (L/2))).card := by
    exact_mod_cast w
  unfold oddFree
  rw [card_image_of_injective]
  · omega
  · intro i j h; dsimp at h; omega

private theorem oddFree_ok {L l : ℕ} (h : l ∈ oddFree L) :
    L<l ∧ l≤2*L ∧ l%2=1 ∧ free l := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  obtain ⟨hj,hn⟩ := mem_sdiff.mp hi
  have j := mem_range.mp hj
  have lo : L < odds L+2*i := by unfold odds; omega
  have up : odds L+2*i ≤ 2*L := by unfold odds; omega
  have od : (odds L+2*i)%2=1 := by unfold odds; omega
  refine ⟨lo,up,od,basic_free lo up od ?_⟩
  exact fun p hp d => hn (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hj,d⟩⟩)

private theorem offset_coprime {p a b i : ℕ} (pr : p.Prime) (po : 3≤p)
    (il : 1≤i) (iu : i≤2) (h : p^2 ∣ a*b+i) : p.Coprime a := by
  apply pr.coprime_iff_not_dvd.mpr
  intro d
  have w := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) h
  have t := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left d b)).mpr w
  have := Nat.le_of_dvd il t
  omega

private def lin (r J v c p : ℕ) :=
  (range J).filter fun i => p^2 ∣ (r+2*i)*v^2+c

private theorem lin_bound {p c : ℕ} (pr : p.Prime) (po : 3≤p) (il : 1≤c) (iu : c≤2)
    (r J v : ℕ) : (lin r J v c p).card ≤ J/p^2+1 := by
  apply countClass (r:=r) _ (filter_subset _ _) ((cop2 pr po).pow_left 2)
  intro i hi j hj
  have x := (mem_filter.mp hi).2
  have y := (mem_filter.mp hj).2
  rw [mul_comm _ (v^2)] at x y
  exact Nat.ModEq.cancel_left_of_coprime ((offset_coprime pr po il iu x).pow_left 2)
    (Nat.ModEq.add_right_cancel' c
      ((Nat.modEq_zero_iff_dvd.mpr x).trans (Nat.modEq_zero_iff_dvd.mpr y).symm))

private theorem quad_aux {p c l x y : ℕ} (pr : p.Prime) (po : 3≤p) (il : 1≤c) (iu : c≤2)
    (h : p^2 ∣ l*x^2+c) (k : p^2 ∣ l*y^2+c) (le : x≤y) :
    x ≡ y [MOD p^2] ∨ p^2 ∣ x+y := by
  have eq : x^2 ≡ y^2 [MOD p^2] := Nat.ModEq.cancel_left_of_coprime
    ((offset_coprime pr po il iu h).pow_left 2) (Nat.ModEq.add_right_cancel' c
      ((Nat.modEq_zero_iff_dvd.mpr h).trans (Nat.modEq_zero_iff_dvd.mpr k).symm))
  have d := (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left le 2)).mp eq
  have sub : y^2-x^2=(y-x)*(x+y) := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [add_tsub_cancel_left]
    apply Nat.sub_eq_of_eq_add
    ring
  rw [sub] at d
  have px : ¬p∣x := by
    rw [mul_comm l] at h
    have z := pr.coprime_iff_not_dvd.mp (offset_coprime pr po il iu h)
    exact fun dx => z (dvd_pow dx (by decide : 2 ≠ 0))
  by_cases a : p ∣ y-x
  · have z : ¬p∣x+y := by
      intro u
      have w := Nat.dvd_sub u a
      rw [show x+y-(y-x)=2*x by omega] at w
      exact px ((cop2 pr po).dvd_of_dvd_mul_left w)
    exact Or.inl ((Nat.modEq_iff_dvd' le).mpr
      (((pr.coprime_iff_not_dvd.mpr z).pow_left 2).dvd_of_dvd_mul_right d))
  · exact Or.inr (((pr.coprime_iff_not_dvd.mpr a).pow_left 2).dvd_of_dvd_mul_left d)

private theorem quad_eq {p c l x y : ℕ} (pr : p.Prime) (po : 3≤p) (il : 1≤c) (iu : c≤2)
    (h : p^2 ∣ l*x^2+c) (k : p^2 ∣ l*y^2+c) :
    x ≡ y [MOD p^2] ∨ p^2 ∣ x+y := by
  rcases le_total x y with le|le
  · exact quad_aux pr po il iu h k le
  · exact (quad_aux pr po il iu k h le).imp Nat.ModEq.symm (by rw [add_comm y];exact id)

private def quad (r J l c p : ℕ) :=
  (range J).filter fun i => p^2 ∣ l*(r+2*i)^2+c

private theorem quad_bound {p c : ℕ} (pr : p.Prime) (po : 3≤p) (il : 1≤c) (iu : c≤2)
    (r J l : ℕ) : (quad r J l c p).card ≤ 2*(J/p^2+1) := by
  let S := quad r J l c p
  by_cases e : S.Nonempty
  · obtain ⟨i,hi⟩ := e
    let a := fun j => r+2*i ≡ r+2*j [MOD p^2]
    let b := fun j => p^2∣r+2*i+(r+2*j)
    have u : S ⊆ S.filter a ∪ S.filter b := by
      intro j hj
      have t := quad_eq pr po il iu (mem_filter.mp hi).2 (mem_filter.mp hj).2
      exact mem_union.mpr (t.imp (fun h => mem_filter.mpr ⟨hj,h⟩) (fun h => mem_filter.mpr ⟨hj,h⟩))
    have co := (cop2 pr po).pow_left 2
    have sub : S ⊆ range J := filter_subset _ _
    have ca := countClass (r:=r) (S.filter a) (Subset.trans (filter_subset _ _) sub) co
      (fun j hj k hk => (Nat.ModEq.symm (mem_filter.mp hj).2).trans (mem_filter.mp hk).2)
    have cb := countClass (r:=r) (S.filter b) (Subset.trans (filter_subset _ _) sub) co
      (fun j hj k hk => Nat.ModEq.add_left_cancel' (r+2*i)
        ((Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hj).2).trans
        (Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hk).2).symm))
    exact (card_le_card u).trans ((card_union_le _ _).trans (by omega))
  · change S.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp e,card_empty]; omega

private def linBad (L v p : ℕ) :=
  basic (odds L) (L/2) p ∪ lin (odds L) (L/2) v 1 p ∪ lin (odds L) (L/2) v 2 p

private def evenStart (V : ℕ) := V+2-V%2

private def quadBad (V l p : ℕ) :=
  quad (evenStart V) (V/2) l 1 p ∪ quad (evenStart V) (V/2) l 2 p

private def row (N r : ℕ) (b : ℕ → Finset ℕ) :=
  (sift (primesTo (1000000*N)) (N/2) b).image fun i => r+2*i

private theorem row_card {N r : ℕ} {b : ℕ → Finset ℕ}
    (lo : 2 ≤ N) (small : 240*(primesTo (1000000*N)).card ≤ N/2)
    (bound : ∀ p : ℕ, p.Prime → 3≤p → (b p).card ≤ 4 * ((N/2)/p^2+1)) :
    N ≤ 90*(row N r b).card := by
  have u := ample (M:=1000000*N) (b:=b) (fun _ h => in_primes.mp h) small
    (fun p hp => bound p (in_primes.mp hp).1 (in_primes.mp hp).2.1)
  unfold row
  rw [card_image_of_injective]
  · omega
  · intro i j h; dsimp at h; omega

private theorem linRow_card {L : ℕ} (lo : 3≤L)
    (fewP : 240*(primesTo (1000000*L)).card ≤ L/2) (v : ℕ) :
    L ≤ 90*(row L (odds L) (linBad L v)).card := by
  apply row_card (by omega) fewP
  intro p pr po
  have a := basic_bound pr po (odds L) (L/2)
  have b := lin_bound (c:=1) pr po le_rfl (by decide) (odds L) (L/2) v
  have c := lin_bound (c:=2) pr po (by decide) le_rfl (odds L) (L/2) v
  unfold linBad
  refine (card_union_le _ _).trans ?_
  have d := card_union_le (basic (odds L) (L/2) p) (lin (odds L) (L/2) v 1 p)
  omega

private theorem quadRow_card {V : ℕ} (lo : 2≤V)
    (fewP : 240*(primesTo (1000000*V)).card ≤ V/2) (l : ℕ) :
    V ≤ 90*(row V (evenStart V) (quadBad V l)).card := by
  apply row_card lo fewP
  intro p pr po
  have a := quad_bound (c:=1) pr po le_rfl (by decide) (evenStart V) (V/2) l
  have b := quad_bound (c:=2) pr po (by decide) le_rfl (evenStart V) (V/2) l
  unfold quadBad
  exact (card_union_le _ _).trans (by omega)

private def clear (M l v : ℕ) : Prop := ∀ p:ℕ, p.Prime → p ≤ 1000000*M →
  ¬ p^2∣l*v^2+1 ∧ ¬ p^2∣l*v^2+2

private theorem clear_of_odd {M l v : ℕ} (ev : 2∣v)
    (h : ∀ p ∈ primesTo (1000000*M), ¬ p^2∣l*v^2+1 ∧ ¬ p^2∣l*v^2+2) :
    clear M l v := by
  intro p pr hp
  by_cases po : 3≤p
  · exact h p (in_primes.mpr ⟨pr,po,hp⟩)
  have := pr.two_le
  have e : p=2 := by omega
  subst p
  have d : 2^2 ∣ l*v^2 := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd ev 2) l
  rw [← Nat.dvd_add_iff_right d, ← Nat.dvd_add_iff_right d]
  decide

private theorem linRow_ok {L v l : ℕ} (ev : 2∣v) (h : l ∈ row L (odds L) (linBad L v)) :
    L<l ∧ l≤2*L ∧ l%2=1 ∧ free l ∧ clear L l v := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  obtain ⟨hj,hn⟩ := mem_sdiff.mp hi
  have j := mem_range.mp hj
  have lo : L < odds L+2*i := by unfold odds; omega
  have up : odds L+2*i ≤ 2*L := by unfold odds; omega
  have od : (odds L+2*i)%2=1 := by unfold odds; omega
  refine ⟨lo,up,od,basic_free lo up od ?_,clear_of_odd ev ?_⟩
  · intro p hp d
    obtain ⟨pr,po,pp⟩ := in_primes.mp (mem_filter.mp hp).1
    exact hn (mem_biUnion.mpr ⟨p,in_primes.mpr ⟨pr,po,by omega⟩,
      mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hj,d⟩))⟩)
  · intro p hp
    exact ⟨fun d => hn (mem_biUnion.mpr ⟨p,hp,
      mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hj,d⟩))⟩),
      fun d => hn (mem_biUnion.mpr ⟨p,hp,mem_union_right _ (mem_filter.mpr ⟨hj,d⟩)⟩)⟩

private theorem quadRow_ok {V l v : ℕ} (h : v ∈ row V (evenStart V) (quadBad V l)) :
    V<v ∧ v≤2*V ∧ 2∣v ∧ clear V l v := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  obtain ⟨hj,hn⟩ := mem_sdiff.mp hi
  have j := mem_range.mp hj
  have lo : V < evenStart V+2*i := by unfold evenStart; omega
  have up : evenStart V+2*i ≤ 2*V := by unfold evenStart; omega
  have ev : 2∣evenStart V+2*i := by unfold evenStart; omega
  refine ⟨lo,up,ev,clear_of_odd ev ?_⟩
  intro p hp
  exact ⟨fun d => hn (mem_biUnion.mpr ⟨p,hp,mem_union_left _ (mem_filter.mpr ⟨hj,d⟩)⟩),
    fun d => hn (mem_biUnion.mpr ⟨p,hp,mem_union_right _ (mem_filter.mpr ⟨hj,d⟩)⟩)⟩

private theorem gather {U W : ℕ} {S : Finset ℕ} {T : ℕ → Finset ℕ}
    (hs : U ≤ 12*S.card) (ht : ∀ a : ℕ, W ≤ 90*(T a).card) :
    ∃ R : Finset (ℕ × ℕ), U*W ≤ 1080*R.card ∧ ∀ x∈R, x.1∈S ∧ x.2∈T x.1 := by
  let R := (S.sigma T).image fun z => (z.1,z.2)
  have h : S.card * W ≤ 90 * ∑ a ∈ S, (T a).card := by
    have a := sum_le_sum (s:=S) (fun i _ => ht i)
    rw [sum_const,smul_eq_mul,← mul_sum] at a
    exact a
  refine ⟨R,?_,?_⟩
  · unfold R
    rw [card_image_of_injective,card_sigma]
    · nlinarith only [h,Nat.mul_le_mul_right W hs]
    · rintro ⟨a,b⟩ ⟨c,d⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      rfl
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact mem_sigma.mp hz

/-- The small-prime part of the sieve, with strict lower endpoints. The auxiliary
parameter keeps the (very large) fixed threshold out of numeral reduction. -/
theorem small_quant {k L V : ℕ} (rate : 3840000000 ≤ k)
    (hl : 3 ≤ L) (hv : 2 ≤ V) (large : 960*2^k ≤ max L V) :
    ∃ S : Finset (ℕ × ℕ), L*V ≤ 1080*S.card ∧ ∀ x∈S,
      L < x.1 ∧ x.1 ≤ 2*L ∧ x.1%2=1 ∧ V < x.2 ∧ x.2 ≤ 2*V ∧ 2∣x.2 ∧
      Box90.free x.1 ∧ ∀ p:ℕ, p.Prime → p ≤ 1000000*max L V →
        ¬ p^2∣x.1*x.2^2+1 ∧ ¬ p^2∣x.1*x.2^2+2 := by
  have f := few_large rate large
  rcases le_total V L with vl|lv
  · rw [max_eq_left vl] at f ⊢
    have e : V ≤ 12*(evens V).card := by
      unfold evens
      rw [card_image_of_injective,card_range]
      · omega
      · intro i j h; dsimp at h; omega
    obtain ⟨R,c,u⟩ := gather (T:=fun v => row L (odds L) (linBad L v)) e (linRow_card hl f)
    refine ⟨R.image Prod.swap,?_,?_⟩
    · rw [card_image_of_injective R Prod.swap_injective,mul_comm L]
      exact c
    · intro x hx
      obtain ⟨⟨v,l⟩,hy,rfl⟩ := mem_image.mp hx
      obtain ⟨a,b⟩ := u (v,l) hy
      obtain ⟨v1,v2,ev⟩ := evens_ok a
      obtain ⟨l1,l2,od,sq,g⟩ := linRow_ok ev b
      exact ⟨l1,l2,od,v1,v2,ev,sq,g⟩
  · rw [max_eq_right lv] at f ⊢
    obtain ⟨R,c,u⟩ := gather (T:=fun l => row V (evenStart V) (quadBad V l))
      (oddFree_card L hl) (quadRow_card hv f)
    refine ⟨R,c,?_⟩
    intro x hx
    obtain ⟨a,b⟩ := u x hx
    obtain ⟨l1,l2,od,sq⟩ := oddFree_ok a
    obtain ⟨v1,v2,ev,g⟩ := quadRow_ok b
    exact ⟨l1,l2,od,v1,v2,ev,sq,g⟩

private theorem strict_aux {k : ℕ} (rate : 3840000000 ≤ k) :
    ∃ N : ℕ, ∀ L V : ℕ, 3 ≤ L → 2 ≤ V → N ≤ max L V →
    ∃ S : Finset (ℕ × ℕ), L*V ≤ 1000000*S.card ∧ ∀ x∈S,
      L < x.1 ∧ x.1 ≤ 2*L ∧ x.1%2=1 ∧ V < x.2 ∧ x.2 ≤ 2*V ∧ 2∣x.2 ∧
      Box90.free x.1 ∧ ∀ p:ℕ, p.Prime → p ≤ 1000000*max L V →
        ¬ p^2∣x.1*x.2^2+1 ∧ ¬ p^2∣x.1*x.2^2+2 := by
  refine ⟨960*2^k,?_⟩
  intro L V hl hv large
  obtain ⟨S,c,u⟩ := small_quant rate hl hv large
  exact ⟨S,by omega,u⟩

theorem small_strict :
    ∃ N : ℕ, ∀ L V : ℕ, 3 ≤ L → 2 ≤ V → N ≤ max L V →
    ∃ S : Finset (ℕ × ℕ), L*V ≤ 1000000*S.card ∧ ∀ x∈S,
      L < x.1 ∧ x.1 ≤ 2*L ∧ x.1%2=1 ∧ V < x.2 ∧ x.2 ≤ 2*V ∧ 2∣x.2 ∧
      Box90.free x.1 ∧ ∀ p:ℕ, p.Prime → p ≤ 1000000*max L V →
        ¬ p^2∣x.1*x.2^2+1 ∧ ¬ p^2∣x.1*x.2^2+2 :=
  strict_aux (k:=3840000000) le_rfl

theorem small :
    ∃ N : ℕ, ∀ L V : ℕ, 3 ≤ L → 2 ≤ V → N ≤ max L V →
    ∃ S : Finset (ℕ × ℕ), L*V ≤ 1000000*S.card ∧ ∀ x∈S,
      L ≤ x.1 ∧ x.1 ≤ 2*L ∧ x.1%2=1 ∧ V ≤ x.2 ∧ x.2 ≤ 2*V ∧ 2∣x.2 ∧
      Box90.free x.1 ∧ ∀ p:ℕ, p.Prime → p ≤ 1000000*max L V →
        ¬ p^2∣x.1*x.2^2+1 ∧ ¬ p^2∣x.1*x.2^2+2 := by
  obtain ⟨N,h⟩ := small_strict
  refine ⟨N,?_⟩
  intro L V hl hv large
  obtain ⟨S,c,u⟩ := h L V hl hv large
  refine ⟨S,c,?_⟩
  intro x hx
  obtain ⟨l,a,b,v,w⟩ := u x hx
  exact ⟨l.le,a,b,v.le,w⟩

#print axioms small_quant
#print axioms small_strict
#print axioms small
end Bi91
