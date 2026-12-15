import Interface91
import Mathlib.Algebra.Squarefree.Basic

/-! Mahler R3 §6, S91 R1. Arithmetic of the three absolute squarefree
    radicands, and recovery of a parameter pair from the unordered triple. -/
namespace K91
open Finset

def biA (s : Shape) (l v : ℕ) : ℕ :=
  if s = .low then l*(l*v^2+1) else l

def biB (s : Shape) (l v : ℕ) : ℕ :=
  if s = .low then l*(l*v^2+2) else l*v^2+1

def biC (s : Shape) (l v : ℕ) : ℕ :=
  if s = .low then (l*v^2+1)*(l*v^2+2) else l*(l*v^2+1)

def biRad (s : Shape) (l v : ℕ) : Finset ℕ := {biA s l v, biB s l v, biC s l v}

private theorem radFree {x : ℕ} (fx : Box90.free x) : Squarefree x := by
  intro d hd
  exact Nat.isUnit_iff.mpr (fx d (by rwa [sq]))

private theorem radFreeMul {x y : ℕ} (fx : Box90.free x) (fy : Box90.free y)
    (co : Nat.Coprime x y) : Squarefree (x*y) :=
  squarefree_mul_iff.mpr ⟨Nat.coprime_iff_isRelPrime.mp co, radFree fx, radFree fy⟩

theorem biRadSpec (s : Shape) {l v : ℕ} (h : BiOK l v) :
    let A := biA s l v
    let B := biB s l v
    let C := biC s l v
    1 < A ∧ A < B ∧ B < C ∧ Squarefree A ∧ Squarefree B ∧ Squarefree C ∧
    A*B=C*(A.gcd B)^2 ∧ (A:ℝ)*B*C=(multi s l ((l:ℝ)*v^2+1))^2 := by
  obtain ⟨hl,hv,_,_,fl,fm,fn,clm,cln,cmn⟩ := h
  have ll : 1 < l := by omega
  have lp : 0 < l := by omega
  have vp : 0 < v := by omega
  have mp : 0 < l*v^2+1 := by omega
  have np : 0 < l*v^2+2 := by omega
  have lm : l < l*v^2+1 := Nat.lt_succ_of_le (Nat.le_mul_of_pos_right _ (pow_pos vp 2))
  by_cases low : s = .low
  · simp only [biA,biB,biC,multi,ite_eq_left low]
    refine ⟨ll.trans_le (Nat.le_mul_of_pos_right _ mp),
      Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) lp,
      Nat.mul_lt_mul_of_pos_right lm np,
      radFreeMul fl fm clm, radFreeMul fl fn cln, radFreeMul fm fn cmn, ?_, ?_⟩
    · rw [Nat.gcd_mul_left,cmn.gcd_eq_one,mul_one]
      ring
    · push_cast
      ring
  · simp only [biA,biB,biC,multi,ite_eq_right low]
    refine ⟨ll,lm,?_,radFree fl,radFree fm,radFreeMul fl fm clm,?_,?_⟩
    · simpa using Nat.mul_lt_mul_of_pos_right ll mp
    · rw [clm.gcd_eq_one,one_pow,mul_one]
    · push_cast
      ring

private theorem sortedPair {x y z a b c : ℕ}
    (xy : x < y) (yz : y < z) (ab : a < b) (bc : b < c)
    (eq : ({x,y,z} : Finset ℕ) = {a,b,c}) : x=a ∧ y=b := by
  have xmem : x ∈ ({a,b,c} : Finset ℕ) := by rw [← eq]; simp
  have amem : a ∈ ({x,y,z} : Finset ℕ) := by rw [eq]; simp
  have ymem : y ∈ ({a,b,c} : Finset ℕ) := by rw [← eq]; simp
  have bmem : b ∈ ({x,y,z} : Finset ℕ) := by rw [eq]; simp
  simp only [mem_insert,mem_singleton] at xmem amem ymem bmem
  omega

theorem biRadInj (s : Shape) {l v a b : ℕ} (h : BiOK l v) (g : BiOK a b)
    (eq : biRad s l v = biRad s a b) : (l,v)=(a,b) := by
  obtain ⟨_,ab,bc,_⟩ := biRadSpec s h
  obtain ⟨_,de,ef,_⟩ := biRadSpec s g
  obtain ⟨ae,be⟩ := sortedPair ab bc de ef eq
  have lp : 0 < l := lt_of_lt_of_le (by decide : 0 < 3) h.1
  have recovered : l=a ∧ l*v^2+1 = a*b^2+1 := by
    by_cases low : s = .low
    · simp only [biA,biB,ite_eq_left low] at ae be
      obtain ⟨_,_,_,_,_,_,_,_,_,cmn⟩ := h
      obtain ⟨_,_,_,_,_,_,_,_,_,cde⟩ := g
      have e := congrArg₂ Nat.gcd ae be
      rw [Nat.gcd_mul_left,Nat.gcd_mul_left,cmn.gcd_eq_one,cde.gcd_eq_one,mul_one,mul_one] at e
      subst a
      exact ⟨rfl,Nat.mul_left_cancel lp ae⟩
    · simp only [biA,biB,ite_eq_right low] at ae be
      exact ⟨ae,be⟩
  obtain ⟨rfl,em⟩ := recovered
  have e := Nat.mul_left_cancel lp (Nat.add_right_cancel em)
  exact Prod.ext rfl ((Nat.pow_left_inj (by decide : 2 ≠ 0)).mp e)

#print axioms biRadSpec
#print axioms biRadInj
end K91

