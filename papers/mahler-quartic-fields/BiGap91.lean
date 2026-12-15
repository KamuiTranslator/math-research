import BiSmall91
import Common91
import Mathlib.Data.Finset.Max

/-! S91 R1, R3 §6 Lemma 8, large squares.
    Fixed (ℓ,r,i): anchor the determinant at the least denominator.
    The proof uses only integer inequalities, including when p/v is unreduced. -/
open Finset
namespace Bi91
set_option maxHeartbeats 1500000

private theorem slope {l r i p q v w : ℕ}
    (ipos : 0 < i) (h : r*p^2 = l*v^2+i) (k : r*q^2 = l*w^2+i)
    (lt : v < w) : q*v < p*w := by
  by_contra! bad
  have b := Nat.mul_le_mul_left r (Nat.pow_le_pow_left bad 2)
  have c := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left lt (by decide : 2 ≠ 0)) ipos
  nlinarith only [b,c,congrArg (· * w^2) h,congrArg (· * v^2) k]

private theorem det_bound {l r i p q v w : ℕ}
    (lpos : 1 ≤ l) (rpos : 1 ≤ r) (itop : i ≤ 2)
    (h : r*p^2 = l*v^2+i) (k : r*q^2 = l*w^2+i)
    (top : w ≤ 2*v) : p*w ≤ q*v+4 := by
  have lb : w ≤ r*q := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    calc
      w^2 ≤ l*w^2 := Nat.le_mul_of_pos_left _ lpos
      _ ≤ r*q^2 := by omega
      _ ≤ r*(r*q^2) := Nat.le_mul_of_pos_left _ rpos
      _ = (r*q)^2 := by ring
  by_contra! bad
  have b := Nat.mul_le_mul_left r (Nat.pow_le_pow_left bad.le 2)
  have c : i*w^2 ≤ 4*(r*q)*v := by
    calc
      i*w^2 ≤ 2*(r*q*(2*v)) := by rw [sq]; exact Nat.mul_le_mul itop (Nat.mul_le_mul lb top)
      _ = _ := by ring
  nlinarith only [rpos,b,c,congrArg (· * w^2) h,congrArg (· * v^2) k,
    Nat.zero_le (i*v^2),Nat.zero_le (r*q*v)]

theorem slice_bound {l r i V : ℕ} (lpos : 1 ≤ l) (rpos : 1 ≤ r)
    (ipos : 1 ≤ i) (itop : i ≤ 2) (vpos : 1 ≤ V) (S : Finset ℕ)
    (ok : ∀ v ∈ S, V ≤ v ∧ v ≤ 2*V ∧ ∃ p : ℕ, r*p^2 = l*v^2+i) :
    S.card ≤ 5 := by
  classical
  by_cases ne : S.Nonempty
  · let u := S.min' ne
    have hu : u ∈ S := S.min'_mem ne
    have um (v : ℕ) (hv : v ∈ S) : u ≤ v := S.min'_le _ hv
    let p (v : ℕ) := if h : v ∈ S then Classical.choose (ok v h).2.2 else 0
    have ep (v : ℕ) (hv : v ∈ S) : r*(p v)^2 = l*v^2+i := by
      simp only [p,dite_eq_left hv]
      exact Classical.choose_spec (ok v hv).2.2
    let d (v : ℕ) := p u * v - p v * u
    have eq (v : ℕ) (hv : v ∈ S) : p v * u + d v = p u * v := by
      have e : p v * u ≤ p u * v := by
        rcases (um v hv).eq_or_lt with h|h
        · rw [h]
        · exact (slope ipos (ep u hu) (ep v hv) h).le
      exact Nat.add_sub_of_le e
    have inc (v : ℕ) (hv : v ∈ S) (w : ℕ) (hw : w ∈ S) (lt : v < w) :
        d v ≠ d w := by
      intro same
      have h := Nat.mul_lt_mul_of_pos_right (slope ipos (ep v hv) (ep w hw) lt)
        (show 0 < u from vpos.trans (ok u hu).1)
      have h1 := eq v hv
      rw [same] at h1
      nlinarith only [h,congrArg (· * w) h1,congrArg (· * v) (eq w hw),
        Nat.mul_le_mul_left (d w) lt.le]
    rw [← card_range 5]
    apply card_le_card_of_injOn d
    · intro v hv
      have b := det_bound lpos rpos itop (ep u hu) (ep v hv)
        ((ok v hv).2.1.trans (Nat.mul_le_mul_left 2 (ok u hu).1))
      exact mem_range.mpr (by unfold d; omega)
    · intro v hv w hw e
      rcases lt_trichotomy v w with lt|same|gt
      · exact (inc v hv w hw lt e).elim
      · exact same
      · exact (inc w hw v hv gt e.symm).elim
  · rw [not_nonempty_iff_eq_empty.mp ne, card_empty]
    omega

#print axioms slice_bound

/-- All possible denominators in the dyadic interval for one large square slice.
    We deliberately allow non-prime numerators here. -/
noncomputable def denominators (l r i V : ℕ) : Finset ℕ := by
  classical
  exact (range (2*V+1)).filter fun v => V ≤ v ∧ ∃ p : ℕ, r*p^2 = l*v^2+i

def rCount (L V : ℕ) := 9*L*V^2 / (1000000*max L V)^2

noncomputable def large (L V i : ℕ) : Finset (ℕ × ℕ) :=
  (range (2*L)).biUnion fun a => (range (rCount L V)).biUnion fun b =>
    (denominators (a+1) (b+1) i V).image fun v => (a+1,v)

theorem large_card {L V i : ℕ} (vpos : 2 ≤ V) (ipos : 1 ≤ i) (itop : i ≤ 2) :
    (large L V i).card ≤ 2*L*(rCount L V*5) := by
  classical
  unfold large
  refine card_biUnion_le.trans ?_
  have bound (a b : ℕ) :
      ((denominators (a+1) (b+1) i V).image fun v => (a+1,v)).card ≤ 5 := by
    refine card_image_le.trans (slice_bound (by omega : 1 ≤ a+1) (by omega : 1 ≤ b+1)
      ipos itop (by omega : 1 ≤ V) _ ?_)
    intro v hv
    obtain ⟨h,hv,w⟩ := mem_filter.mp hv
    exact ⟨hv,Nat.le_of_lt_succ (mem_range.mp h),w⟩
  calc
    _ ≤ ∑ _ ∈ range (2*L), rCount L V*5 := by
      apply sum_le_sum
      intro a _
      refine card_biUnion_le.trans ?_
      simpa only [sum_const,card_range,smul_eq_mul] using
        (sum_le_sum (s := range (rCount L V)) (fun b _ => bound a b))
    _ = _ := by rw [sum_const,card_range,smul_eq_mul]

theorem rCount_bound {L V : ℕ} (vpos : 2 ≤ V) :
    40000000*rCount L V ≤ V := by
  let t := max L V
  have lt : L ≤ t := le_max_left _ _
  have vt : V ≤ t := le_max_right _ _
  have tp : 0 < t := by omega
  have b : rCount L V*(1000000*t)^2 ≤ 9*L*V^2 := Nat.div_mul_le_self _ _
  have c : 9*L*V^2 ≤ 9*V*t^2 := by
    calc
      _ = 9*V*(L*V) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by rw [sq]; exact Nat.mul_le_mul lt vt)
  apply le_of_mul_le_mul_right _ (show 0 < t^2 by positivity)
  nlinarith only [b,c,Nat.zero_le (V*t^2)]

theorem large_total {L V : ℕ} (vpos : 2 ≤ V) :
    2000000*(large L V 1 ∪ large L V 2).card ≤ L*V := by
  have h1 := large_card (L:=L) vpos le_rfl (by decide)
  have h2 := large_card (L:=L) vpos (i:=2) (by decide) le_rfl
  nlinarith only [card_union_le (large L V 1) (large L V 2),h1,h2,
    Nat.mul_le_mul_left L (rCount_bound (L:=L) vpos)]

theorem mem_large {L V i l v p : ℕ} (lp : 3 ≤ L) (vp : 2 ≤ V)
    (ipos : 1 ≤ i) (itop : i ≤ 2)
    (lo : L ≤ l) (hi : l ≤ 2*L) (vlo : V ≤ v) (vhi : v ≤ 2*V)
    (big : 1000000*max L V < p) (dvd : p^2 ∣ l*v^2+i) : (l,v) ∈ large L V i := by
  classical
  obtain ⟨r,eq⟩ := dvd
  rw [mul_comm (p^2)] at eq
  have rp : 0 < r := by
    by_contra! z
    rw [show r=0 by omega,zero_mul] at eq
    omega
  have cap : r ≤ rCount L V := by
    have lv : 2 ≤ L*V^2 := by
      have vp2 : 0 < V^2 := by positivity
      exact (show 2 ≤ L by omega).trans (Nat.le_mul_of_pos_right _ vp2)
    have pp : 0 < 1000000*max L V := by positivity
    refine (Nat.le_div_iff_mul_le (pow_pos pp 2)).mpr ?_
    calc
      _ ≤ r*p^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left big.le 2)
      _ = l*v^2+i := eq.symm
      _ ≤ 9*L*V^2 := by
        nlinarith only [lv,itop,Nat.mul_le_mul hi (Nat.pow_le_pow_left vhi 2)]
  refine mem_biUnion.mpr ⟨l-1,mem_range.mpr (by omega),?_⟩
  refine mem_biUnion.mpr ⟨r-1,mem_range.mpr (by omega),?_⟩
  rw [show l-1+1=l by omega, show r-1+1=r by omega]
  exact mem_image.mpr ⟨v, mem_filter.mpr ⟨mem_range.mpr (by omega),vlo,p,eq.symm⟩,rfl⟩

theorem free_of_cut {L V i l v : ℕ} (lp : 3 ≤ L) (vp : 2 ≤ V)
    (ipos : 1 ≤ i) (itop : i ≤ 2)
    (lo : L ≤ l) (hi : l ≤ 2*L) (vlo : V ≤ v) (vhi : v ≤ 2*V)
    (small : ∀ p : ℕ, p.Prime → p ≤ 1000000*max L V → ¬ p^2 ∣ l*v^2+i)
    (safe : (l,v) ∉ large L V i) : Box90.free (l*v^2+i) := by
  intro d hd
  by_contra bad
  obtain ⟨p,pr,hp⟩ := Nat.exists_prime_and_dvd bad
  have hpp := dvd_trans (pow_dvd_pow_of_dvd hp 2) hd
  rcases le_or_gt p (1000000*max L V) with sm|bg
  · exact small p pr sm hpp
  · exact safe (mem_large lp vp ipos itop lo hi vlo vhi bg hpp)

theorem pairwise {l v : ℕ} (odd : l%2=1) :
    Nat.Coprime l (l*v^2+1) ∧ Nat.Coprime l (l*v^2+2) ∧
    Nat.Coprime (l*v^2+1) (l*v^2+2) := by
  have co : Nat.Coprime l 2 := Nat.coprime_two_right.mpr ⟨l/2,by omega⟩
  refine ⟨?_,?_,?_⟩
  · rw [add_comm,mul_comm l,Nat.coprime_add_mul_right_right]
    exact Nat.coprime_one_right _
  · rwa [add_comm,mul_comm l,Nat.coprime_add_mul_right_right]
  · rw [show l*v^2+2=l*v^2+1+1 by omega,Nat.coprime_self_add_right]
    exact Nat.coprime_one_right _

#print axioms large_total
#print axioms free_of_cut
#print axioms pairwise

theorem finish_strict {L V : ℕ} (lp : 3 ≤ L) (vp : 2 ≤ V)
    (S : Finset (ℕ × ℕ)) (card : L*V ≤ 1000000*S.card)
    (ok : ∀ x∈S, L < x.1 ∧ x.1 ≤ 2*L ∧ x.1%2=1 ∧ V < x.2 ∧ x.2 ≤ 2*V ∧
      2∣x.2 ∧ Box90.free x.1 ∧ ∀ p:ℕ, p.Prime → p ≤ 1000000*max L V →
        ¬ p^2∣x.1*x.2^2+1 ∧ ¬ p^2∣x.1*x.2^2+2) :
    ∃ T : Finset (ℕ × ℕ), L*V ≤ 2000000*T.card ∧
      ∀ x∈T, L < x.1 ∧ x.1 ≤ 2*L ∧ x.1%2=1 ∧ V < x.2 ∧ x.2 ≤ 2*V ∧
      2∣x.2 ∧ Box90.free x.1 ∧ Box90.free (x.1*x.2^2+1) ∧ Box90.free (x.1*x.2^2+2) ∧
      Nat.Coprime x.1 (x.1*x.2^2+1) ∧ Nat.Coprime x.1 (x.1*x.2^2+2) ∧
      Nat.Coprime (x.1*x.2^2+1) (x.1*x.2^2+2) := by
  let E := large L V 1 ∪ large L V 2
  refine ⟨S \ E,?_,?_⟩
  · have e : 2000000*E.card ≤ L*V := large_total vp
    have f := card_le_card_sdiff_add_card (s:=S) (t:=E)
    omega
  · intro x hx
    obtain ⟨inS,h⟩ := mem_sdiff.mp hx
    obtain ⟨lo,hi,odd,vlo,vhi,even,fl,tests⟩ := ok x inS
    refine ⟨lo,hi,odd,vlo,vhi,even,fl,?_,?_,pairwise odd⟩
    · exact free_of_cut lp vp le_rfl (by decide) lo.le hi vlo.le vhi
        (fun p pr bd => (tests p pr bd).1) (fun z => h (mem_union_left _ z))
    · exact free_of_cut lp vp (by decide) le_rfl lo.le hi vlo.le vhi
        (fun p pr bd => (tests p pr bd).2) (fun z => h (mem_union_right _ z))
#print axioms finish_strict

/-- Interface for the independent small-prime sieve, before subtracting the large squares. -/
def SmallInput : Prop :=
  ∃ N : ℕ, ∀ L V : ℕ, 3 ≤ L → 2 ≤ V → N ≤ max L V →
    ∃ S : Finset (ℕ × ℕ), L*V ≤ 1000000*S.card ∧
      ∀ x∈S, L < x.1 ∧ x.1 ≤ 2*L ∧ x.1%2=1 ∧ V < x.2 ∧ x.2 ≤ 2*V ∧
        2∣x.2 ∧ Box90.free x.1 ∧ ∀ p:ℕ, p.Prime → p ≤ 1000000*max L V →
          ¬ p^2∣x.1*x.2^2+1 ∧ ¬ p^2∣x.1*x.2^2+2

theorem bi_strict_of_small (input : SmallInput) :
    ∃ N : ℕ, ∀ L V : ℕ, 3 ≤ L → 2 ≤ V → N ≤ max L V →
    ∃ S : Finset (ℕ × ℕ), L*V ≤ 2000000*S.card ∧
      ∀ x∈S, L < x.1 ∧ x.1 ≤ 2*L ∧ x.1%2=1 ∧ V < x.2 ∧ x.2 ≤ 2*V ∧
      2∣x.2 ∧ Box90.free x.1 ∧ Box90.free (x.1*x.2^2+1) ∧ Box90.free (x.1*x.2^2+2) ∧
      Nat.Coprime x.1 (x.1*x.2^2+1) ∧ Nat.Coprime x.1 (x.1*x.2^2+2) ∧
      Nat.Coprime (x.1*x.2^2+1) (x.1*x.2^2+2) := by
  obtain ⟨N,h⟩ := input
  refine ⟨N,?_⟩
  intro L V lp vp ht
  obtain ⟨S,card,ok⟩ := h L V lp vp ht
  exact finish_strict lp vp S card ok

theorem bi_of_small (input : SmallInput) :
    ∃ N : ℕ, ∀ L V : ℕ, 3 ≤ L → 2 ≤ V → N ≤ max L V →
    ∃ S : Finset (ℕ × ℕ), L*V ≤ 2000000*S.card ∧
      ∀ x∈S, L ≤ x.1 ∧ x.1 ≤ 2*L ∧ x.1%2=1 ∧ V ≤ x.2 ∧ x.2 ≤ 2*V ∧
      2∣x.2 ∧ Box90.free x.1 ∧ Box90.free (x.1*x.2^2+1) ∧ Box90.free (x.1*x.2^2+2) ∧
      Nat.Coprime x.1 (x.1*x.2^2+1) ∧ Nat.Coprime x.1 (x.1*x.2^2+2) ∧
      Nat.Coprime (x.1*x.2^2+1) (x.1*x.2^2+2) := by
  obtain ⟨N,h⟩ := bi_strict_of_small input
  refine ⟨N,?_⟩
  intro L V lp vp ht
  obtain ⟨S,card,ok⟩ := h L V lp vp ht
  refine ⟨S,card,?_⟩
  intro x hx
  obtain ⟨a,b,c,d,e⟩ := ok x hx
  exact ⟨a.le,b,c,d.le,e⟩

theorem bi_real_of_small (input : SmallInput) :
    ∃ N : ℕ, ∀ L V : ℝ, 3 ≤ L → 2 ≤ V → (N:ℝ) ≤ max L V →
    ∃ S : Finset (ℕ × ℕ), L*V ≤ 8000000*(S.card:ℝ) ∧
      ∀ x∈S, L ≤ x.1 ∧ (x.1:ℝ) ≤ 2*L ∧ V ≤ x.2 ∧ (x.2:ℝ) ≤ 2*V ∧
        K91.BiOK x.1 x.2 := by
  obtain ⟨N,h⟩ := bi_strict_of_small input
  refine ⟨N,?_⟩
  intro L V lp vp ht
  have l3 : 3 ≤ ⌊L⌋₊ := Nat.le_floor (by norm_num; exact lp)
  have v2 : 2 ≤ ⌊V⌋₊ := Nat.le_floor (by norm_num; exact vp)
  have ge : N ≤ max ⌊L⌋₊ ⌊V⌋₊ := by
    rcases le_max_iff.mp ht with ll|vv
    · exact le_max_of_le_left (Nat.le_floor ll)
    · exact le_max_of_le_right (Nat.le_floor vv)
  obtain ⟨S,card,ok⟩ := h _ _ l3 v2 ge
  have l0 := Nat.floor_le (show 0 ≤ L by linarith)
  have v0 := Nat.floor_le (show 0 ≤ V by linarith)
  have l1 := Nat.lt_floor_add_one L
  have v1 := Nat.lt_floor_add_one V
  refine ⟨S,?_,?_⟩
  · have c : (⌊L⌋₊:ℝ)*⌊V⌋₊ ≤ 2000000*(S.card:ℝ) := by exact_mod_cast card
    have hl : L ≤ 2*(⌊L⌋₊:ℝ) := by linarith
    have hv : V ≤ 2*(⌊V⌋₊:ℝ) := by linarith
    nlinarith only [c,mul_le_mul hl hv (by linarith) (by positivity)]
  · intro x hx
    obtain ⟨a,b,c,d,e,f,rest⟩ := ok x hx
    have a' : (⌊L⌋₊:ℝ)+1 ≤ x.1 := by exact_mod_cast Nat.succ_le_of_lt a
    have d' : (⌊V⌋₊:ℝ)+1 ≤ x.2 := by exact_mod_cast Nat.succ_le_of_lt d
    have b' : (x.1:ℝ) ≤ 2*(⌊L⌋₊:ℝ) := by exact_mod_cast b
    have e' : (x.2:ℝ) ≤ 2*(⌊V⌋₊:ℝ) := by exact_mod_cast e
    exact ⟨l1.le.trans a',by linarith,v1.le.trans d',by linarith,
      l3.trans a.le,v2.trans d.le,c,f,rest⟩

theorem bi_strict :
    ∃ N : ℕ, ∀ L V : ℕ, 3 ≤ L → 2 ≤ V → N ≤ max L V →
    ∃ S : Finset (ℕ × ℕ), L*V ≤ 2000000*S.card ∧
      ∀ x∈S, L < x.1 ∧ x.1 ≤ 2*L ∧ x.1%2=1 ∧ V < x.2 ∧ x.2 ≤ 2*V ∧
      2∣x.2 ∧ Box90.free x.1 ∧ Box90.free (x.1*x.2^2+1) ∧ Box90.free (x.1*x.2^2+2) ∧
      Nat.Coprime x.1 (x.1*x.2^2+1) ∧ Nat.Coprime x.1 (x.1*x.2^2+2) ∧
      Nat.Coprime (x.1*x.2^2+1) (x.1*x.2^2+2) :=
  bi_strict_of_small small_strict

theorem bi :
    ∃ N : ℕ, ∀ L V : ℕ, 3 ≤ L → 2 ≤ V → N ≤ max L V →
    ∃ S : Finset (ℕ × ℕ), L*V ≤ 2000000*S.card ∧
      ∀ x∈S, L ≤ x.1 ∧ x.1 ≤ 2*L ∧ x.1%2=1 ∧ V ≤ x.2 ∧ x.2 ≤ 2*V ∧
      2∣x.2 ∧ Box90.free x.1 ∧ Box90.free (x.1*x.2^2+1) ∧ Box90.free (x.1*x.2^2+2) ∧
      Nat.Coprime x.1 (x.1*x.2^2+1) ∧ Nat.Coprime x.1 (x.1*x.2^2+2) ∧
      Nat.Coprime (x.1*x.2^2+1) (x.1*x.2^2+2) :=
  bi_of_small small_strict

theorem bi_real :
    ∃ N : ℕ, ∀ L V : ℝ, 3 ≤ L → 2 ≤ V → (N:ℝ) ≤ max L V →
    ∃ S : Finset (ℕ × ℕ), L*V ≤ 8000000*(S.card:ℝ) ∧
      ∀ x∈S, L ≤ x.1 ∧ (x.1:ℝ) ≤ 2*L ∧ V ≤ x.2 ∧ (x.2:ℝ) ≤ 2*V ∧
        K91.BiOK x.1 x.2 :=
  bi_real_of_small small_strict

#print axioms bi_strict
#print axioms bi
#print axioms bi_real
end Bi91
