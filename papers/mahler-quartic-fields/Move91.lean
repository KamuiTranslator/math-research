import Uniform90
import Qsmall91
import Mathlib.Tactic.Choose
import Transfer88
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open Finset
namespace Move91
set_option maxHeartbeats 2500000

-- A one-dimensional packing bound. Equal ordinates must coincide.
theorem packing (s : Finset ℕ) (f : ℕ → ℝ)
    (space : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → f x ≤ f y → 1 ≤ f y - f x)
    (ne : s.Nonempty) :
    ∃ x ∈ s, ∃ y ∈ s, (s.card:ℝ) ≤ 1 + (f y - f x) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    obtain ⟨m,hm,min⟩ := s.exists_min_image f ne
    have ec : ((s.erase m).card:ℝ) + 1 = (s.card:ℝ) := by
      exact_mod_cast card_erase_add_one hm
    by_cases h : (s.erase m).Nonempty
    · obtain ⟨x,hx,y,hy,span⟩ := ih _ (erase_ssubset hm)
        (fun a ha b hb => space a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)) h
      refine ⟨m,hm,y,mem_of_mem_erase hy,?_⟩
      obtain ⟨ne',mem⟩ := mem_erase.mp hx
      linarith only [span,ec,space m hm x mem ne'.symm (min x mem)]
    · refine ⟨m,hm,m,hm,?_⟩
      rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero] at ec
      linarith only [ec]

-- A fixed quotient r = q / p². The ordinates are scaled reduced fractions.
theorem slice (s : Finset ℕ) (p b : ℕ → ℕ) {T L H : ℝ} {r : ℕ}
    (t0 : 0 < T) (l : 1 ≤ L) (h : 0 < H) (rp : 0 < r)
    (data : ∀ x ∈ s, 0 < p x ∧ (p x).Coprime (b x) ∧ x = r*(p x)^2 ∧
       T ≤ (b x:ℝ) ∧ (b x:ℝ) ≤ 2*T ∧ L*(b x:ℝ)^2 < (x:ℝ) ∧ (x:ℝ) ≤ L*(b x:ℝ)^2+H) :
    (s.card:ℝ) ≤ 1 + 4*H/Real.sqrt r := by
  let f (x : ℕ) := 4*T^2*((p x:ℝ)/b x)
  have bpos : ∀ x ∈ s, 0 < (b x:ℝ) := fun x hx => t0.trans_le (data x hx).2.2.2.1
  have gap : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → f x ≤ f y → 1 ≤ f y - f x := by
    intro x hx y hy ne le
    have b0 := bpos x hx
    have c0 := bpos y hy
    have e : p x*b y ≤ p y*b x := by
      exact_mod_cast (div_le_div_iff₀ b0 c0).mp (le_of_mul_le_mul_left le (by positivity : 0 < 4*T^2))
    have g : p x*b y ≠ p y*b x := by
      intro eq
      have z := Moving88.reduced (data x hx).2.1 (data y hy).2.1 (by exact_mod_cast b0) eq
      exact ne (by rw [(data x hx).2.2.1,(data y hy).2.2.1,z.1])
    have g' : (p x:ℝ)*b y+1 ≤ (p y:ℝ)*b x := by
      exact_mod_cast (show p x*b y+1 ≤ p y*b x from lt_of_le_of_ne e g)
    unfold f
    rw [←mul_sub,div_sub_div _ _ c0.ne' b0.ne',←mul_div_assoc,le_div_iff₀ (by positivity)]
    have bet := mul_le_mul (data y hy).2.2.2.2.1 (data x hx).2.2.2.2.1 b0.le (by positivity)
    nlinarith only [bet,mul_le_mul_of_nonneg_right g' (sq_nonneg T)]
  by_cases ns : s.Nonempty
  · obtain ⟨x,hx,y,hy,span⟩ := packing s f gap ns
    by_cases lt : f x < f y
    · have b0 := bpos x hx
      have c0 := bpos y hy
      have ord := (div_lt_div_iff₀ b0 c0).mp (lt_of_mul_lt_mul_left lt (by positivity : 0 ≤ 4*T^2))
      obtain ⟨p0,_,xe,xb,xb',xl,_⟩ := data x hx
      obtain ⟨q0,_,ye,yb,_,yl,yu⟩ := data y hy
      have xe' : (x:ℝ) = (r:ℝ)*(p x:ℝ)^2 := by exact_mod_cast xe
      have ye' : (y:ℝ) = (r:ℝ)*(p y:ℝ)^2 := by exact_mod_cast ye
      rw [xe'] at xl
      rw [ye'] at yl yu
      have rt : 0 < Real.sqrt (r:ℝ) := by positivity
      have delta := Moving88.detBound b0 c0 (by exact_mod_cast p0 : 0 < (p x:ℝ))
        (by exact_mod_cast q0 : 0 < (p y:ℝ)) rt (Real.sq_sqrt (by positivity)) l
        xl yl yu (by linarith only [xb',yb]) ord
      refine span.trans (add_le_add_right ?_ _)
      unfold f
      rw [←mul_sub,div_sub_div _ _ c0.ne' b0.ne',←mul_div_assoc,
          div_le_div_iff₀ (by positivity) rt]
      have bc : T^2 ≤ (b y:ℝ)*b x := by rw [sq]; exact mul_le_mul yb xb t0.le c0.le
      nlinarith only [mul_lt_mul_of_pos_left delta (sq_pos_of_pos t0),mul_le_mul_of_nonneg_left bc h.le]
    · have g : 0 ≤ 4*H/Real.sqrt r := by positivity
      linarith only [span,le_of_not_gt lt,g]
  · rw [not_nonempty_iff_eq_empty.mp ns,card_empty,Nat.cast_zero]; positivity

theorem sum_slices (N : ℕ) (H : ℝ) (h : 0 < H) :
    (∑ i ∈ range N, (1 + 4*H/Real.sqrt ((i+1:ℕ):ℝ))) ≤ (N:ℝ) + 8*H*Real.sqrt N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ]
    have e : 4*H/Real.sqrt ((n:ℝ)+1) ≤ 8*H*(Real.sqrt ((n:ℝ)+1)-Real.sqrt n) := by
      rw [div_le_iff₀ (by positivity)]
      let x := Real.sqrt ((n:ℝ)+1)
      let y := Real.sqrt (n:ℝ)
      have xx : x^2 = (n:ℝ)+1 := Real.sq_sqrt (by positivity)
      have yy : y^2 = (n:ℝ) := Real.sq_sqrt (by positivity)
      have u : 1 ≤ 2*(x-y)*x := by nlinarith only [sq_nonneg (x-y),xx,yy]
      change 4*H ≤ 8*H*(x-y)*x
      nlinarith only [mul_le_mul_of_nonneg_left u h.le]
    linarith only [ih,e]

#print axioms slice
#print axioms sum_slices
end Move91

namespace Move91
set_option maxHeartbeats 2500000

-- Each b has at most three large prime divisors once H³ dominates 2T.
theorem few_factors (P : Finset ℕ) {b : ℕ} {H : ℝ} (bp : 0 < b)
    (h : 1 < H) (small : (b:ℝ) ≤ H^3)
    (test : ∀ p ∈ P, p.Prime ∧ p ∣ b ∧ H < (p:ℝ)) :
    P.card ≤ 3 := by
  by_cases hs : P.card ≤ 3
  · exact hs
  have h' : 3 < P.card := by omega
  have hm : H^P.card ≤ ∏ p ∈ P, (p:ℝ) := by
    clear hs h'
    induction P using Finset.induction_on with
    | empty => simp
    | @insert x s nx ih =>
      rw [card_insert_of_notMem nx,pow_succ',prod_insert nx]
      have e := (test x (mem_insert_self x s)).2.2.le
      exact mul_le_mul e (ih (fun p hp => test p (mem_insert_of_mem hp))) 
        (pow_nonneg (by linarith only [h]) _) (by positivity)
  have sm : P ⊆ b.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨(test p hp).1,(test p hp).2.1,bp.ne'⟩
  have u : (∏ p ∈ P,(p:ℝ)) ≤ b := by
    rw [←Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd bp ((prod_dvd_prod_of_subset P b.primeFactors (fun p => p) sm).trans
      (Nat.prod_primeFactors_dvd b))
  exact False.elim ((not_lt_of_ge small) ((pow_lt_pow_right₀ h h').trans_le (hm.trans u)))

theorem same_multiple {x y p : ℕ} {H X : ℝ} (h : 1 ≤ H) (pp : H < (p:ℝ))
    (a : X < (x:ℝ)) (a' : (x:ℝ) ≤ X+H) (d : p^2 ∣ x)
    (b : X < (y:ℝ)) (b' : (y:ℝ) ≤ X+H) (e : p^2 ∣ y) :
    x = y := by
  have hp : H < (p:ℝ)^2 := by nlinarith only [pp,h]
  rcases lt_trichotomy x y with l|l|l
  · have t := Nat.le_of_dvd (Nat.sub_pos_of_lt l) (Nat.dvd_sub e d)
    have v : (p:ℝ)^2 ≤ (y:ℝ)-x := by rw [←Nat.cast_sub l.le]; exact_mod_cast t
    linarith only [hp,v,a,b']
  · exact l
  · have t := Nat.le_of_dvd (Nat.sub_pos_of_lt l) (Nat.dvd_sub d e)
    have v : (p:ℝ)^2 ≤ (x:ℝ)-y := by rw [←Nat.cast_sub l.le]; exact_mod_cast t
    linarith only [hp,v,b,a']

theorem singular (s : Finset ℕ) (p b : ℕ → ℕ) {T : ℕ} {L H : ℝ}
    (tp : 0 < T) (h : 1 < H) (sm : 2*(T:ℝ) ≤ H^3)
    (data : ∀ x ∈ s, (p x).Prime ∧ p x ∣ b x ∧ H < (p x:ℝ) ∧ (p x)^2 ∣ x ∧
       T ≤ b x ∧ b x ≤ 2*T ∧ L*(b x:ℝ)^2 < (x:ℝ) ∧ (x:ℝ) ≤ L*(b x:ℝ)^2+H) :
    s.card ≤ 3*(T+1) := by
  have maps : Set.MapsTo b ↑s ↑(Icc T (2*T)) := fun x hx => by
    obtain ⟨_,_,_,_,lo,hi,_⟩ := data x hx
    exact mem_Icc.mpr ⟨lo,hi⟩
  rw [card_eq_sum_card_fiberwise maps]
  calc
    _ ≤ ∑ _ ∈ Icc T (2*T), 3 := by
      apply sum_le_sum
      intro z hz
      obtain ⟨zl,zu⟩ := mem_Icc.mp hz
      let w := s.filter (fun x => b x = z)
      have ev : ∀ x ∈ w, (p x).Prime ∧ p x ∣ z ∧ H < (p x:ℝ) ∧ (p x)^2 ∣ x ∧
          L*(z:ℝ)^2 < (x:ℝ) ∧ (x:ℝ) ≤ L*(z:ℝ)^2+H := by
        intro x hx
        obtain ⟨hx',rfl⟩ := mem_filter.mp hx
        obtain ⟨a,c,d,e,_,_,g⟩ := data x hx'
        exact ⟨a,c,d,e,g⟩
      have inj : Set.InjOn p ↑w := by
        intro x hx y hy eq
        obtain ⟨_,_,pp,dx,ax,bx⟩ := ev x hx
        obtain ⟨_,_,_,dy,ay,by'⟩ := ev y hy
        rw [←eq] at dy
        exact same_multiple h.le pp ax bx dx ay by' dy
      change w.card ≤ 3
      rw [←card_image_of_injOn inj]
      apply few_factors _ (tp.trans_le zl) h ((show (z:ℝ) ≤ 2*T by exact_mod_cast zu).trans sm)
      intro q hq
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
      obtain ⟨a,c,d,_⟩ := ev x hx
      exact ⟨a,c,d⟩
    _ = 3*(T+1) := by rw [sum_const,smul_eq_mul,Nat.card_Icc]; omega

#print axioms singular
end Move91

namespace Move91
set_option maxHeartbeats 2500000

-- Size bounds, including the endpoint case T = 1.
theorem quotient_bound {T b p x r : ℕ} {L H R : ℝ} (tp : 0 < T)
    (hp : 0 < H) (h : H ≤ T) (hw : H*100*R = T) (ll : 1 ≤ L) (lu : L ≤ 2)
    (_lo : T ≤ b) (hi : b ≤ 2*T) (pp : H < (p:ℝ)) (e : x = r*p^2)
    (a : L*(b:ℝ)^2 < (x:ℝ)) (c : (x:ℝ) ≤ L*(b:ℝ)^2 + H) :
    0 < r ∧ r ≤ ⌊90000*R^2⌋₊ := by
  have u : (b:ℝ) ≤ 2*T := by exact_mod_cast hi
  have v : 1 ≤ (T:ℝ) := by exact_mod_cast tp
  have up : (x:ℝ) ≤ 9*(T:ℝ)^2 := by
    nlinarith only [c,mul_le_mul_of_nonneg_right lu (sq_nonneg (b:ℝ)),h,v,
       pow_le_pow_left₀ (by positivity : 0 ≤ (b:ℝ)) u 2]
  have eq : (x:ℝ) = (r:ℝ)*(p:ℝ)^2 := by exact_mod_cast e
  constructor
  · by_contra! r0
    rw [Nat.eq_zero_of_le_zero r0,Nat.cast_zero,zero_mul] at eq
    linarith only [a,eq,mul_nonneg (show 0 ≤ L by linarith only [ll]) (sq_nonneg (b:ℝ))]
  · apply Nat.le_floor
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
    calc
      _ ≤ (r:ℝ)*(p:ℝ)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le pp.le 2) (by positivity)
      _ ≤ 9*(T:ℝ)^2 := eq ▸ up
      _ = 90000*R^2*H^2 := by rw [←hw]; ring

theorem regular (s : Finset ℕ) (p b r : ℕ → ℕ) {T : ℕ} {L H R : ℝ}
    (tp : 0 < T) (hp : 0 < H) (h : H ≤ T) (hw : H*100*R = T) (rp : 0 < R)
    (ll : 1 ≤ L) (lu : L ≤ 2)
    (data : ∀ x ∈ s, (p x).Prime ∧ ¬ p x ∣ b x ∧ H < (p x:ℝ) ∧ x = r x*(p x)^2 ∧
       T ≤ b x ∧ b x ≤ 2*T ∧ L*(b x:ℝ)^2 < (x:ℝ) ∧ (x:ℝ) ≤ L*(b x:ℝ)^2+H) :
    (s.card:ℝ) ≤ 90000*R^2+24*T := by
  let N := ⌊90000*R^2⌋₊
  have bound : ∀ x ∈ s, 0 < r x ∧ r x ≤ N := by
    intro x hx
    obtain ⟨_,_,pp,e,lo,hi,a,c⟩ := data x hx
    exact quotient_bound tp hp h hw ll lu lo hi pp e a c
  have maps : Set.MapsTo (fun x => r x - 1) ↑s ↑(range N) := by
    intro x hx
    obtain ⟨l,u⟩ := bound x hx
    exact mem_range.mpr (show r x - 1 < N by omega)
  rw [card_eq_sum_card_fiberwise maps,Nat.cast_sum]
  calc
    _ ≤ ∑ i ∈ range N, (1 + 4*H/Real.sqrt ((i+1:ℕ):ℝ)) := by
      apply sum_le_sum
      intro i _
      apply slice _ p b (by exact_mod_cast tp : 0 < (T:ℝ)) ll hp (Nat.succ_pos i)
      intro x hx
      obtain ⟨mem,e⟩ := mem_filter.mp hx
      obtain ⟨pr,nd,_,prod,l,u,a,c⟩ := data x mem
      have rn := (bound x mem).1
      have eq : r x = i+1 := by omega
      rw [eq] at prod
      exact ⟨pr.pos,pr.coprime_iff_not_dvd.mpr nd,prod,by exact_mod_cast l,by exact_mod_cast u,a,c⟩
    _ ≤ (N:ℝ) + 8*H*Real.sqrt N := sum_slices N H hp
    _ ≤ _ := by
      have nf : (N:ℝ) ≤ 90000*R^2 := Nat.floor_le (by positivity)
      have sf : Real.sqrt N ≤ 300*R := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith only [nf]⟩
      linarith only [nf,hw,mul_le_mul_of_nonneg_left sf hp.le]

#print axioms regular
end Move91

namespace Move91
set_option maxHeartbeats 2500000

-- Choose one witness per discarded q, irrespective of the number of square factors.
theorem large (s : Finset ℕ) {T : ℕ} {L H R : ℝ}
    (tp : 0 < T) (hp : 1 < H) (h : H ≤ T) (hw : H*100*R = T) (rp : 0 < R)
    (sm : 2*(T:ℝ) ≤ H^3) (ll : 1 ≤ L) (lu : L ≤ 2)
    (data : ∀ x ∈ s, ∃ b p r : ℕ, p.Prime ∧ H < (p:ℝ) ∧ x = r*p^2 ∧
       T ≤ b ∧ b ≤ 2*T ∧ L*(b:ℝ)^2 < (x:ℝ) ∧ (x:ℝ) ≤ L*(b:ℝ)^2+H) :
    (s.card:ℝ) ≤ 90000*R^2+30*T := by
  choose! b p r ok using data
  let S := s.filter (fun x => p x ∣ b x)
  let V := s.filter (fun x => ¬ p x ∣ b x)
  have sf : S.card ≤ 3*(T+1) := by
    apply singular S p b tp hp sm (L:=L)
    intro x hx
    obtain ⟨mem,dvd⟩ := mem_filter.mp hx
    obtain ⟨pr,pp,e,rest⟩ := ok x mem
    exact ⟨pr,dvd,pp,⟨r x,e.trans (Nat.mul_comm _ _)⟩,rest⟩
  have vf : (V.card:ℝ) ≤ 90000*R^2+24*T := by
    apply regular V p b r tp (by linarith only [hp]) h hw rp ll lu
    intro x hx
    obtain ⟨mem,nd⟩ := mem_filter.mp hx
    obtain ⟨pr,rest⟩ := ok x mem
    exact ⟨pr,nd,rest⟩
  have ec : S.card + V.card = s.card := card_filter_add_card_filter_not _
  have g : (s.card:ℝ) ≤ (V.card:ℝ) + 6*T := by exact_mod_cast (show s.card ≤ V.card+6*T by omega)
  linarith only [vf,g]

#print axioms large
end Move91

namespace Move91
set_option maxHeartbeats 2500000

theorem separated {T x y : ℕ} {L H : ℝ} (h : H ≤ T) (ll : 1 ≤ L)
    (xl : T ≤ x) (xy : x < y) :
    L*(x:ℝ)^2+H ≤ L*(y:ℝ)^2 := by
  have g : (x:ℝ)+1 ≤ (y:ℝ) := by exact_mod_cast xy
  have m : (T:ℝ) ≤ x := by exact_mod_cast xl
  have u : (T:ℝ) ≤ (y:ℝ)^2-(x:ℝ)^2 := by
    nlinarith only [m, pow_le_pow_left₀ (by positivity : 0 ≤ (x:ℝ)+1) g 2, Nat.cast_nonneg (α:=ℝ) x]
  nlinarith only [h,u,mul_le_mul_of_nonneg_right ll
    (le_trans (Nat.cast_nonneg T) u)]

theorem join (S : ℕ → Finset ℕ) {D T : ℕ} {L H : ℝ}
    (h : H ≤ T) (ll : 1 ≤ L) (hp : 0 < H)
    (data : ∀ b : ℕ, H ≤ 100 * ((S b).card:ℝ) ∧ ∀ q ∈ S b,
      L*(b:ℝ)^2 < (q:ℝ) ∧ (q:ℝ) ≤ L*(b:ℝ)^2+H ∧ Odd q ∧ Nat.Coprime q D ∧
      ∀ p : ℕ, p.Prime → (p:ℝ) ≤ H → ¬ p^2 ∣ q) :
    ∃ A : Finset ℕ, (T:ℝ)*H ≤ 100 * (A.card:ℝ) ∧ ∀ q ∈ A,
      Odd q ∧ Nat.Coprime q D ∧ (∀ p : ℕ, p.Prime → (p:ℝ) ≤ H → ¬ p^2 ∣ q) ∧
      ∃ b : ℕ, T ≤ b ∧ b ≤ 2*T ∧ L*(b:ℝ)^2 < (q:ℝ) ∧ (q:ℝ) ≤ L*(b:ℝ)^2+H := by
  let I := Icc T (2*T)
  have sep : (↑I : Set ℕ).PairwiseDisjoint S := by
    intro i hi j hj ne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,c,_⟩ := (data i).2 x hx
    obtain ⟨a',c',_⟩ := (data j).2 x hy
    rcases lt_or_gt_of_ne ne with lt|lt
    · exact (not_lt_of_ge (c.trans (separated h ll (mem_Icc.mp hi).1 lt))) a'
    · exact (not_lt_of_ge (c'.trans (separated h ll (mem_Icc.mp hj).1 lt))) a
  refine ⟨I.biUnion S, ?_, ?_⟩
  · rw [card_biUnion sep,Nat.cast_sum,Finset.mul_sum]
    have le : (T:ℝ) ≤ I.card := by
      unfold I
      rw [Nat.card_Icc]
      exact_mod_cast (show T ≤ 2*T+1-T by omega)
    calc
      _ ≤ (I.card:ℝ)*H := mul_le_mul_of_nonneg_right le hp.le
      _ = ∑ _ ∈ I, H := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := sum_le_sum (fun b _ => (data b).1)
  · intro q hq
    obtain ⟨b,hb,mem⟩ := mem_biUnion.mp hq
    obtain ⟨a,c,odd,cop,no⟩ := (data b).2 q mem
    exact ⟨odd,cop,no,b,(mem_Icc.mp hb).1,(mem_Icc.mp hb).2,a,c⟩

theorem scales {T R H : ℝ} (tp : 0 < T) (rp : 1 ≤ R)
    (hp : 0 < H) (hw : H*100*R = T) (bal : (10^6:ℝ)^2 * R^3 ≤ T^2) :
    H ≤ T ∧ 2*T ≤ H^3 ∧ R^2 ≤ H^4 ∧ 90000*R^2 ≤ T*H/10000 := by
  have rp' : 0 < R := by linarith only [rp]
  have h : H ≤ T := by linarith only [mul_le_mul_of_nonneg_left rp hp.le,hp,hw]
  have u : R ≤ H^2 := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos rp')
    rw [←hw] at bal
    nlinarith only [bal,pow_nonneg rp'.le 3]
  have v : 2*T ≤ H^3 := by
    apply le_of_mul_le_mul_right _ (pow_pos rp' 3)
    have eq : T^3 = (H*100*R)^3 := by rw [hw]
    nlinarith only [eq,mul_le_mul_of_nonneg_left bal tp.le,pow_nonneg tp.le 3]
  refine ⟨h,v,?_,?_⟩
  · convert pow_le_pow_left₀ rp'.le u 2 using 1
    ring
  · linarith only [Moving88.budget rp' hw bal,sq_nonneg R]

#print axioms join
#print axioms scales
end Move91

namespace Move91
set_option maxHeartbeats 2500000

-- Lemma 7 in R3. The sieve only needs the reciprocal mass condition on D.
-- The finite set is made of distinct q, each with a witness b in the stated range.
theorem moving : ∃ M : ℝ, ∀ (D T : ℕ) (R : ℝ),
    1 ≤ R → R^2 = D →
    (∑ p ∈ D.primeFactors.filter (fun p : ℕ => 3 ≤ p), 1/(p:ℝ)) ≤ 1/2 →
    M ≤ (T:ℝ) → (10^6 : ℝ)^2 * R^3 ≤ (T:ℝ)^2 →
    ∃ S : Finset ℕ, (T:ℝ)^2 ≤ 100000 * R * (S.card:ℝ) ∧ ∀ q ∈ S,
      0 < q ∧ Odd q ∧ Nat.Coprime q D ∧ Box90.free q ∧
      ∃ b : ℕ, T ≤ b ∧ b ≤ 2*T ∧ 2*R/(R+1)*(b:ℝ)^2 < (q:ℝ) ∧
      (q:ℝ) ≤ 2*R/(R+1)*(b:ℝ)^2 + T/(100*R) := by
  classical
  obtain ⟨m,small⟩ := Qsmall91.small
  let N := max m 10000
  refine ⟨N^3,?_⟩
  intro D T R rl rd good big bal
  have rp : 0 < R := by linarith only [rl]
  have dp : 0 < D := by exact_mod_cast (show (0:ℝ) < D by rw [←rd]; positivity)
  have ng : 10000 ≤ N := le_max_right _ _
  have np : 0 < N := by linarith only [ng]
  have tp := (pow_pos np 3).trans_le big
  have tp' : 0 < T := by exact_mod_cast tp
  let L := 2*R/(R+1)
  let H := T/(100*R)
  have ll : 1 ≤ L := (le_div_iff₀ (by positivity : 0 < R+1)).mpr (by linarith only [rl])
  have lu : L ≤ 2 := (div_le_iff₀ (by positivity : 0 < R+1)).mpr (by linarith)
  have hp : 0 < H := by unfold H; positivity
  have hw : H*100*R = T := by unfold H; field_simp
  obtain ⟨h,sm,poly,err⟩ := scales tp rl hp hw bal
  have hn : N ≤ H := by
    by_contra! g
    have eg := pow_lt_pow_left₀ g hp.le (by decide : 3 ≠ 0)
    linarith only [eg,big,sm,tp]
  have hm : m ≤ H := (le_max_left _ _).trans hn
  have HG := ng.trans hn
  have u (b : ℕ) := small dp
      (show 0 ≤ L*(b:ℝ)^2 from mul_nonneg (by linarith only [ll]) (sq_nonneg _)) hm
      (show (D:ℝ) ≤ H^4 by rw [←rd]; exact poly) good
  choose S ok using u
  obtain ⟨A,ac,am⟩ := join S h ll hp ok
  let G := A.filter (fun q => Box90.free q)
  let B := A.filter (fun q => ¬Box90.free q)
  have bc : (B.card:ℝ) ≤ 90000*R^2 + 30*T := by
    apply large B tp' (by linarith only [HG]) h hw rp sm ll lu
    intro q hq
    obtain ⟨mem,bad⟩ := mem_filter.mp hq
    obtain ⟨_,_,no,b,lo,hi,a,c⟩ := am q mem
    unfold Box90.free at bad
    push Not at bad
    obtain ⟨d,dvd,ne⟩ := bad
    obtain ⟨p,pr,pd⟩ := Nat.exists_prime_and_dvd ne
    have div := dvd_trans (pow_dvd_pow_of_dvd pd 2) dvd
    have pp : H < (p:ℝ) := lt_of_not_ge (fun le => no p pr le div)
    obtain ⟨r,eq⟩ := div
    exact ⟨b,p,r,pr,pp,eq.trans (Nat.mul_comm _ _),lo,hi,a,c⟩
  refine ⟨G,?_,?_⟩
  · have ec : (G.card:ℝ) + B.card = A.card := by
      exact_mod_cast (show G.card + B.card = A.card from card_filter_add_card_filter_not _)
    have g : (T:ℝ)*H ≤ 1000*(G.card:ℝ) := by
      linarith only [ac,bc,err,ec,mul_le_mul_of_nonneg_left HG tp.le,tp]
    calc
      (T:ℝ)^2 = 100*R*((T:ℝ)*H) := by linear_combination -(T:ℝ)*hw
      _ ≤ 100*R*(1000*(G.card:ℝ)) := mul_le_mul_of_nonneg_left g (by positivity)
      _ = _ := by ring
  · intro q hq
    obtain ⟨mem,free⟩ := mem_filter.mp hq
    obtain ⟨odd,cop,_,b,l,u',a,c⟩ := am q mem
    have qp : 0 < (q:ℝ) := (mul_nonneg (by linarith only [ll] : 0 ≤ L)
      (sq_nonneg (b:ℝ))).trans_lt a
    exact ⟨by exact_mod_cast qp,odd,cop,free,b,l,u',a,c⟩

#print axioms moving
end Move91
