import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
open Finset
namespace Box90
set_option maxHeartbeats 2000000

theorem cop2 {p : ℕ} (pr : Nat.Prime p) (po : 3≤p) : Nat.Coprime p 2 :=
  pr.coprime_iff_not_dvd.mpr (fun e => by have := Nat.le_of_dvd (by decide : 0<2) e; omega)

theorem rootsAux {p B x y : ℕ} (pr : Nat.Prime p) (po : 3≤p) (bt : ¬p∣B)
    (h : p^2 ∣ B^2+x^2) (k : p^2 ∣ B^2+y^2) (le : x≤y) :
    x ≡ y [MOD p^2] ∨ p^2 ∣ x+y := by
  have d := Nat.dvd_sub k h
  have sub : B^2+y^2-(B^2+x^2)=(y-x)*(x+y) := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [add_tsub_cancel_left]
    apply Nat.sub_eq_of_eq_add
    ring
  rw [sub] at d
  have px : ¬p∣x := by
    intro e
    have w := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) h
    exact bt (pr.dvd_of_dvd_pow ((Nat.dvd_add_iff_left (dvd_pow e (by decide : 2 ≠ 0))).mpr w))
  by_cases a : p ∣ y-x
  · have z : ¬p∣x+y := by
      intro u
      have w := Nat.dvd_sub u a
      rw [show x+y-(y-x)=2*x by omega] at w
      exact px ((cop2 pr po).dvd_of_dvd_mul_left w)
    exact Or.inl ((Nat.modEq_iff_dvd' le).mpr (((pr.coprime_iff_not_dvd.mpr z).pow_left 2).dvd_of_dvd_mul_right d))
  · exact Or.inr (((pr.coprime_iff_not_dvd.mpr a).pow_left 2).dvd_of_dvd_mul_left d)

theorem roots {p B x y : ℕ} (pr : Nat.Prime p) (po : 3≤p) (bt : ¬p∣B)
    (h : p^2 ∣ B^2+x^2) (k : p^2 ∣ B^2+y^2) :
    x ≡ y [MOD p^2] ∨ p^2 ∣ x+y := by
  rcases le_total x y with le|le
  · exact rootsAux pr po bt h k le
  · exact (rootsAux pr po bt k h le).imp Nat.ModEq.symm (by rw [add_comm y]; exact id)

theorem noThree {B x : ℕ} (bt : ¬3∣B) (h : 3^2 ∣ B^2+x^2) : False := by
  have a := Nat.dvd_iff_mod_eq_zero.mp (dvd_trans (by decide : 3∣(3:ℕ)^2) h)
  rw [Nat.add_mod, Nat.pow_mod, Nat.pow_mod x] at a
  rw [Nat.dvd_iff_mod_eq_zero] at bt
  have w : B%3=1 ∨ B%3=2 := by omega
  have z : x%3=0 ∨ x%3=1 ∨ x%3=2 := by omega
  rcases w with w|w <;> rcases z with z|z|z <;> rw [w,z] at a <;> norm_num at a

theorem countClass {J r d : ℕ} (s : Finset ℕ) (sub : s ⊆ range J)
    (cop : Nat.Coprime d 2)
    (same : ∀ i ∈ s, ∀ j ∈ s, r+2*i ≡ r+2*j [MOD d]) :
    s.card ≤ J/d+1 := by
  have le : s.card ≤ (range (J/d+1)).card := by
    apply card_le_card_of_injOn (fun i => i/d)
    · intro i hi
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp (sub hi)).le))
    · intro i hi j hj eq
      have w : i%d=j%d := Nat.ModEq.cancel_left_of_coprime cop
        (Nat.ModEq.add_left_cancel' r (same i hi j hj))
      change i/d=j/d at eq
      rw [← Nat.div_add_mod i d,← Nat.div_add_mod j d,eq,w]
  simpa using le

def bad (p B r J : ℕ) := (range J).filter fun i => p^2 ∣ B^2+(r+2*i)^2

theorem singular {p B r J : ℕ} (pr : Nat.Prime p) (po : 3≤p) (bt : p∣B) :
    (bad p B r J).card ≤ J/p+1 := by
  apply countClass (r:=r) _ (filter_subset _ _) (cop2 pr po)
  have z (i : ℕ) (hi : i ∈ bad p B r J) : r+2*i ≡ 0 [MOD p] := by
    have h := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) (mem_filter.mp hi).2
    exact Nat.modEq_zero_iff_dvd.mpr (pr.dvd_of_dvd_pow
      ((Nat.dvd_add_iff_right (dvd_pow bt (by decide : 2 ≠ 0))).mpr h))
  exact fun i hi j hj => (z i hi).trans (z j hj).symm

theorem regular {p B r J : ℕ} (pr : Nat.Prime p) (po : 3≤p) (bt : ¬p∣B) :
    (bad p B r J).card ≤ if p=3 then 0 else 2*(J/p^2+1) := by
  by_cases e : (bad p B r J).Nonempty
  · obtain ⟨i,hi⟩ := e
    split
    · subst p; exact (noThree bt (mem_filter.mp hi).2).elim
    let a := fun j => r+2*i ≡ r+2*j [MOD p^2]
    let b := fun j => p^2∣r+2*i+(r+2*j)
    let S := bad p B r J
    have u : S ⊆ S.filter a ∪ S.filter b := by
      intro j hj
      have t := roots pr po bt (mem_filter.mp hi).2 (mem_filter.mp hj).2
      exact mem_union.mpr (t.imp (fun h => mem_filter.mpr ⟨hj,h⟩) (fun h => mem_filter.mpr ⟨hj,h⟩))
    have co := (cop2 pr po).pow_left 2
    have sub : S ⊆ range J := filter_subset _ _
    have ca := countClass (r:=r) (S.filter a) (Subset.trans (filter_subset _ _) sub) co
      (fun j hj k hk => (Nat.ModEq.symm (mem_filter.mp hj).2).trans (mem_filter.mp hk).2)
    have cb := countClass (r:=r) (S.filter b) (Subset.trans (filter_subset _ _) sub) co
      (fun j hj k hk => Nat.ModEq.add_left_cancel' (r+2*i)
        ((Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hj).2).trans
        (Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hk).2).symm))
    exact (card_le_card u).trans ((card_union_le _ _).trans
      (by omega))
  · rw [not_nonempty_iff_eq_empty.mp e,card_empty]; omega

theorem multiples {p U : ℕ} (pr : Nat.Prime p) (po : 3≤p)
    (S : Finset ℕ) (ok : ∀ b ∈ S, 0<b ∧ b≤2*U ∧ 2∣b) :
    (S.filter (p ∣ ·)).card ≤ U/p := by
  let V := S.filter (p ∣ ·)
  have v : ∀ b ∈ V, 2*p ∣ b := by
    intro b hb
    exact (cop2 pr po).symm.mul_dvd_of_dvd_of_dvd
      (ok b (mem_filter.mp hb).1).2.2 (mem_filter.mp hb).2
  rw [←card_range (U/p)]
  apply card_le_card_of_injOn (fun b => b/(2*p)-1)
  · intro b hb
    have j := Nat.mul_div_cancel' (v b hb)
    have zz := ok b (mem_filter.mp hb).1
    have n : 0<b/(2*p) := Nat.pos_of_ne_zero (by intro e;rw [e,mul_zero] at j;omega)
    have l : b/(2*p)≤U/p := by
      apply (Nat.le_div_iff_mul_le (by omega : 0<p)).mpr
      nlinarith only [j,zz.2.1]
    exact mem_range.mpr (by change b/(2*p)-1<U/p;omega)
  · intro b hb c hc eq
    have f (t : ℕ) (h : t ∈ V) := Nat.mul_div_cancel' (v t h)
    have n (t : ℕ) (h : t ∈ V) : 0<t/(2*p) := by
      have w := f t h
      have z := (ok t (mem_filter.mp h).1).1
      exact Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at w;omega)
    have h1:=n b hb
    have h2:=n c hc
    change b/(2*p)-1=c/(2*p)-1 at eq
    exact (f b hb).symm.trans ((congrArg (2*p*·) (by omega : b/(2*p)=c/(2*p))).trans (f c hc))

def excluded (S P : Finset ℕ) (r J : ℕ) : ℕ :=
  ∑ b ∈ S, (P.biUnion fun p => bad p b r J).card

def cap (H U J p : ℕ) : ℕ := H * (if p=3 then 0 else 2*(J/p^2+1)) + (U/p)*(J/p+1)

theorem single_prime {p U r J : ℕ} (pr : Nat.Prime p) (po : 3≤p)
    (S : Finset ℕ) (ok : ∀ b ∈ S, 0<b ∧ b≤2*U ∧ 2∣b) :
    ∑ b ∈ S, (bad p b r J).card ≤ cap S.card U J p := by
  let f := if p=3 then 0 else 2*(J/p^2+1)
  have br : ∀ b ∈ S, (bad p b r J).card ≤ f + if p∣b then J/p+1 else 0 := by
    intro b _
    split
    next h => exact le_add_left (singular pr po h)
    next h => exact le_add_right (regular pr po h)
  refine (sum_le_sum br).trans ?_
  rw [sum_add_distrib,←sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (multiples pr po S ok)) _

theorem finite_sieve {U r J : ℕ} (S P : Finset ℕ)
    (ok : ∀ b ∈ S, 0<b ∧ b≤2*U ∧ 2∣b)
    (pp : ∀ p ∈ P, Nat.Prime p ∧ 3≤p) :
    excluded S P r J ≤ ∑ p ∈ P, cap S.card U J p := by
  unfold excluded
  refine (sum_le_sum fun b _ => card_biUnion_le).trans ?_
  rw [sum_comm]
  exact sum_le_sum fun p hp => single_prime (pp p hp).1 (pp p hp).2 S ok

#print axioms roots
#print axioms regular
#print axioms singular
#print axioms multiples
#print axioms finite_sieve
end Box90
