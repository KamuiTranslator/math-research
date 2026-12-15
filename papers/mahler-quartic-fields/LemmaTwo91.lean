import CyLink91Base
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! S91 R1, paper R3 §2 Lemma 2. General positive B,C, including either
    sign of A. The imported statements from the literature are isolated
    in PPW and ParamUnique below (Paudel–Petersen–Wang §2.2, p.6,
    https://arxiv.org/pdf/2510.00295v1). We use the integral basis display.
    LatticeRule states the standard determinant rule in precisely the form
    needed here. No field-specific index or lattice inclusion is an input. -/

namespace LemmaTwo91
noncomputable section
set_option maxHeartbeats 2500000
open Module

variable {K : Type} [Field K] [Algebra ℚ K]

/-- Finite extension of degree four, with four automorphisms in a cyclic group. -/
def CyclicQuartic (K : Type) [Field K] [Algebra ℚ K] : Prop :=
  finrank ℚ K = 4 ∧ IsCyclic (K ≃ₐ[ℚ] K) ∧ Nat.card (K ≃ₐ[ℚ] K) = 4

private def fixes (g : K ≃ₐ[ℚ] K) : IntermediateField ℚ K where
  carrier := {x | g x = x}
  zero_mem' := map_zero g
  one_mem' := map_one g
  add_mem' := by
    intro x y hx hy
    exact (map_add g x y).trans (congrArg₂ (·+·) hx hy)
  mul_mem' := by
    intro x y hx hy
    exact (map_mul g x y).trans (congrArg₂ (·*·) hx hy)
  algebraMap_mem' := g.commutes
  inv_mem' := by
    intro x hx
    exact (map_inv₀ g x).trans (congrArg Inv.inv hx)

private theorem quad_fixed [FiniteDimensional ℚ K] (g : K ≃ₐ[ℚ] K)
    (L : IntermediateField ℚ K) (h : finrank ℚ L = 2) : L ≤ fixes (g*g) := by
  classical
  intro x hx
  change g (g x) = x
  by_contra hn
  have ne : g x ≠ x := by intro e; exact hn ((congrArg g e).trans e)
  let a : L →ₐ[ℚ] K := L.val
  let b := g.toAlgHom.comp a
  let c := g.toAlgHom.comp b
  have ab : a ≠ b := by intro e; exact ne (congrArg (fun f : L →ₐ[ℚ] K => f ⟨x,hx⟩) e.symm)
  have ac : a ≠ c := by intro e; exact hn (congrArg (fun f : L →ₐ[ℚ] K => f ⟨x,hx⟩) e.symm)
  have bc : b ≠ c := by
    intro e
    exact ne (g.injective (congrArg (fun f : L →ₐ[ℚ] K => f ⟨x,hx⟩) e.symm))
  let T : Finset (L →ₐ[ℚ] K) := {a,b,c}
  have ht : T.card = 3 := by simp [T,ab,ac,bc]
  have lim := card_algHom_le_finrank ℚ L K
  have le : T.card ≤ Nat.card (L →ₐ[ℚ] K) := by
    let := Fintype.ofFinite (L →ₐ[ℚ] K)
    simpa only [Nat.card_eq_fintype_card] using T.card_le_univ
  omega

/-- Uniqueness from cyclicity. A generator squared fixes every quadratic
    subfield: otherwise restricting the first three powers yields three
    different embeddings of a degree-two field. -/
theorem quadratic [FiniteDimensional ℚ K] (cyc : CyclicQuartic K)
    (b : Basis (Fin 4) ℚ K) (one : b 0 = 1)
    (D : ℕ) (sq : (b 1)^2 = (D:K)) :
    finrank ℚ (IntermediateField.adjoin ℚ ({b 1} : Set K)) = 2 ∧
    ∀ L : IntermediateField ℚ K, finrank ℚ L = 2 →
      L = IntermediateField.adjoin ℚ ({b 1} : Set K) := by
  obtain ⟨g,hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp cyc.2.1
  have ord : orderOf g = 4 := (orderOf_eq_card_of_zpowers_eq_top hg).trans cyc.2.2
  let E := fixes (g*g)
  have e : E ≠ ⊤ := by
    intro eq
    have sqg : g^2 = 1 := by
      rw [pow_two]
      ext x
      have : x ∈ E := eq ▸ IntermediateField.mem_top
      exact this
    have : (4:ℕ) ∣ 2 := ord ▸ orderOf_dvd_of_pow_eq_one sqg
    omega
  have bound : finrank ℚ E ≤ 2 := by
    have t := (Module.finrank_mul_finrank ℚ E K).trans cyc.1
    have lo : 2 ≤ finrank E K := by
      have p : 0 < finrank E K := Module.finrank_pos
      have n := mt IntermediateField.finrank_eq_one_iff_eq_top.mp e
      omega
    nlinarith
  let F := IntermediateField.adjoin ℚ ({b 1} : Set K)
  have incl : F ≤ E := by
    apply IntermediateField.adjoin_simple_le_iff.mpr
    change g (g (b 1)) = b 1
    have ss : (g (b 1))^2 = (b 1)^2 := by rw [←map_pow,sq,map_natCast]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ss with r|r
    · rw [r,r]
    · rw [r,map_neg,r,neg_neg]
  have nr : finrank ℚ F ≠ 1 := by
    intro h
    obtain ⟨q,hq⟩ := IntermediateField.mem_bot.mp
      (IntermediateField.finrank_adjoin_simple_eq_one_iff.mp h)
    have ee : q • b 0 = b 1 := by rw [one,Algebra.smul_def,mul_one,hq]
    have rr := congrArg (fun x => b.repr x 1) ee
    simp [Basis.repr_self] at rr
  have lo : 0 < finrank ℚ F := Module.finrank_pos
  have top := IntermediateField.finrank_le_of_le_right incl
  have two : finrank ℚ F = 2 := by omega
  have eq : F = E := IntermediateField.eq_of_le_of_finrank_le incl (by omega)
  refine ⟨two, ?_⟩
  intro L h
  exact (IntermediateField.eq_of_le_of_finrank_le (quad_fixed g L h)
    (show finrank ℚ E ≤ finrank ℚ L by omega)).trans eq.symm

#print axioms quadratic

inductive Kind where
  | plain
  | mixed
  | half
  | plus
  | minus

open Kind

def coeff : Kind → ℕ
  | plain => 256
  | mixed => 64
  | half => 16
  | plus | minus => 1

def count : Kind → ℕ
  | plain => 1
  | mixed => 2
  | half => 4
  | plus | minus => 16

/-- Hudson–Williams bases from the display in PPW, in terms of the
    ordered radical basis (1,R,α,α'). -/
def columns (b : Basis (Fin 4) ℚ K) : Kind → Fin 4 → K
  | plain => b
  | mixed => ![b 0, (b 0+b 1)/2, b 2, b 3]
  | half => ![b 0, (b 0+b 1)/2, (b 2+b 3)/2, (b 2-b 3)/2]
  | plus => ![b 0, (b 0+b 1)/2, (b 0+b 1+b 2+b 3)/4, (b 0-b 1+b 2-b 3)/4]
  | minus => ![b 0, (b 0+b 1)/2, (b 0+b 1+b 2-b 3)/4, (b 0-b 1+b 2+b 3)/4]

private def back (h : Basis (Fin 4) ℚ K) : Kind → Fin 4 → K
  | plain => h
  | mixed => ![h 0, h 1+h 1-h 0, h 2, h 3]
  | half => ![h 0, h 1+h 1-h 0, h 2+h 3, h 2-h 3]
  | plus => ![h 0, h 1+h 1-h 0, h 2+h 2+h 3+h 3-h 0, h 2+h 2-h 3-h 3-h 1-h 1+h 0]
  | minus => ![h 0, h 1+h 1-h 0, h 2+h 2+h 3+h 3-h 0, h 3+h 3-h 2-h 2+h 1+h 1-h 0]

private theorem back_eq [CharZero K] (b h : Basis (Fin 4) ℚ K) (k : Kind)
    (eq : ⇑h = columns b k) : ⇑b = back h k := by
  funext i
  cases k <;> fin_cases i <;> simp [back,eq,columns] <;> ring

/-- A direct Laplace expansion. -/
theorem determinant [CharZero K] (b h : Basis (Fin 4) ℚ K) (k : Kind)
    (eq : ⇑h = columns b k) : |h.det b| = (count k : ℚ) := by
  rw [Basis.det_apply,back_eq b h k eq,Matrix.det_succ_column_zero,Fin.sum_univ_four]
  cases k <;> norm_num [Basis.toMatrix_apply, back, Basis.repr_self, Matrix.det_fin_three,
    Matrix.submatrix_apply, Finsupp.single_apply, Fin.succAbove_zero, count]

def lattice (b : Basis (Fin 4) ℚ K) := AddSubgroup.closure (Set.range b)

private theorem mem (b : Basis (Fin 4) ℚ K) (i : Fin 4) : b i ∈ lattice b :=
  AddSubgroup.subset_closure (Set.mem_range_self i)

theorem lower [CharZero K] (b h : Basis (Fin 4) ℚ K) (k : Kind)
    (eq : ⇑h = columns b k) : lattice b ≤ lattice h := by
  apply (AddSubgroup.closure_le _).mpr
  rintro x ⟨i,rfl⟩
  change b i ∈ lattice h
  rw [back_eq b h k eq]
  cases k <;> fin_cases i <;> simp [back] <;>
    repeat' first | exact mem h _ | apply (lattice h).add_mem | apply (lattice h).sub_mem

private theorem four_col [CharZero K] (b : Basis (Fin 4) ℚ K) (k : Kind) (i : Fin 4) :
    4 * columns b k i ∈ lattice b := by
  have dbl (x : K) (hx : x ∈ lattice b) : 4 * (x/2) ∈ lattice b := by
    rw [show 4 * (x/2) = x+x by ring]
    exact (lattice b).add_mem hx hx
  have one (x : K) (hx : x ∈ lattice b) : 4 * (x/4) ∈ lattice b := by
    rwa [show 4 * (x/4) = x by ring]
  have four (j : Fin 4) : 4 * b j ∈ lattice b := by
    simpa [nsmul_eq_mul] using (lattice b).nsmul_mem (mem b j) 4
  cases k <;> fin_cases i <;> simp [columns] <;>
    repeat' first | exact four _ | apply dbl | apply one | exact mem b _ |
      apply (lattice b).add_mem | apply (lattice b).sub_mem

theorem upper [CharZero K] (b h : Basis (Fin 4) ℚ K) (k : Kind)
    (eq : ⇑h = columns b k) (x : K) (hx : x ∈ lattice h) : 4*x ∈ lattice b := by
  refine AddSubgroup.closure_induction (p := fun z _ => 4*z ∈ lattice b) ?_ ?_ ?_ ?_ hx
  · rintro y ⟨i,rfl⟩
    rw [eq]
    exact four_col b k i
  · rw [mul_zero]; exact (lattice b).zero_mem
  · intro a c _ _ ha hc
    rw [mul_add]
    exact (lattice b).add_mem ha hc
  · intro a _ ha
    rw [mul_neg]
    exact (lattice b).neg_mem ha

/-- Standard lattice rule, cf. Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient,
    AddSubgroup.relIndex_eq_abs_det. Stated for arbitrary rational bases. -/
def LatticeRule (K : Type) [Field K] [Algebra ℚ K] : Prop :=
  ∀ b h : Basis (Fin 4) ℚ K, lattice b ≤ lattice h →
    ((lattice b).relIndex (lattice h) : ℚ) = |h.det b|

theorem index_eq [CharZero K] (b h : Basis (Fin 4) ℚ K) (k : Kind)
    (eq : ⇑h = columns b k) (rule : LatticeRule K) :
    (lattice b).relIndex (lattice h) = count k := by
  exact_mod_cast (rule b h (lower b h k eq)).trans (determinant b h k eq)

#print axioms determinant
#print axioms lower
#print axioms upper
#print axioms index_eq

/-- The PPW parameter range contains the entire R3 range q=1 or C=1.
    We need no such restriction after using the published integral bases. -/
structure Params where
  B : ℕ
  C : ℕ
  q : ℕ
  imag : Bool
  posB : 0 < B
  posC : 0 < C
  posq : 0 < q
  oddq : q%2 = 1
  freeq : Box90.free q
  freeD : Box90.free (B^2+C^2)
  cop : q.Coprime (B^2+C^2)

def Params.A (p : Params) : ℤ := if p.imag then -(p.q:ℤ) else p.q
def Params.D (p : Params) := p.B^2+p.C^2
def Params.kind (p : Params) : Kind :=
  if p.D%2 = 0 then plain else
  if p.B%2 = 1 then mixed else
  if (p.A+p.B)%4 = 3 then half else
  if p.A%4 = (p.C:ℤ)%4 then plus else minus

/-- Explicitly check that both final branches really select the
    congruences in the published basis display, including A negative. -/
theorem classified (p : Params) :
    match p.kind with
    | plain => p.D%2=0
    | mixed => p.D%2=1 ∧ p.B%2=1
    | half => p.D%2=1 ∧ p.B%2=0 ∧ (p.A+p.B)%4=3
    | plus => p.D%2=1 ∧ p.B%2=0 ∧ (p.A+p.B)%4=1 ∧ p.A%4=(p.C:ℤ)%4
    | minus => p.D%2=1 ∧ p.B%2=0 ∧ (p.A+p.B)%4=1 ∧ p.A%4=(-(p.C:ℤ))%4 := by
  have h : p.A%2=1 := by unfold Params.A; have := p.oddq; split <;> omega
  have hp : p.D%2=1 → p.B%2=0 → p.C%2=1 := by
    intro hd hb
    by_contra hc
    have hc' : p.C%2=0 := by omega
    unfold Params.D at hd
    rw [Nat.add_mod,Nat.pow_mod,Nat.pow_mod p.C,hb,hc'] at hd
    norm_num at hd
  unfold Params.kind
  split_ifs <;> dsimp <;> omega

/-- Raw radical presentation. Equality of the represented fields is
    handled by a rational algebra equivalence, independently of coordinates. -/
structure Radicals (p : Params) (K : Type) [Field K] [Algebra ℚ K] where
  b : Basis (Fin 4) ℚ K
  one : b 0 = 1
  root : (b 1)^2 = (p.D:K)
  rho : (b 2)^2 = (p.A:K)*((p.D:K) + p.B*b 1)
  sigma : (b 3)^2 = (p.A:K)*((p.D:K) - p.B*b 1)
  prod : b 2 * b 3 = (p.A:K) * p.C * b 1
  gen : IntermediateField.adjoin ℚ ({b 2} : Set K) = ⊤

def ringInts (K : Type) [Field K] : AddSubgroup K :=
  (integralClosure ℤ K).toSubring.toAddSubgroup

/-- PPW §2.2, including their equation (2). The natural number disc
    denotes the absolute discriminant of K. -/
structure PPW (p : Params) (K : Type) [Field K] [Algebra ℚ K] (disc : ℕ)
    extends Radicals p K where
  cyclic : IsCyclic (K ≃ₐ[ℚ] K)
  automorphisms : Nat.card (K ≃ₐ[ℚ] K) = 4
  real_iff : (∀ φ : K →ₐ[ℚ] ℂ, ∀ x, (φ x).im = 0) ↔ 0 < p.A
  h : Basis (Fin 4) ℚ K
  hw : ⇑h = columns b p.kind
  ints : lattice h = ringInts K
  eq2 : (disc:ℝ) = (coeff p.kind:ℝ) * (p.A:ℝ)^2 * (p.D:ℝ)^3

/-- The uniqueness assertion of PPW §2.2 is stated for signed A,B,C. -/
def ParamUnique : Prop :=
  ∀ {K L : Type} [Field K] [Algebra ℚ K] [Field L] [Algebra ℚ L] {p u : Params},
    Radicals p K → Radicals u L → (K ≃ₐ[ℚ] L) → p.A = u.A ∧ p.B = u.B ∧ p.C = u.C

variable {p : Params} {disc : ℕ}

theorem recovery {L : Type} [Field L] [Algebra ℚ L] {u : Params}
    (uniq : ParamUnique) (s : Radicals p K) (t : Radicals u L) (iso : K ≃ₐ[ℚ] L) :
    p.D = u.D ∧ p.q = u.q := by
  obtain ⟨ha,hb,hc⟩ := uniq s t iso
  have aq (v : Params) : v.A.natAbs = v.q := by
    unfold Params.A
    split <;> simp
  exact ⟨by simp [Params.D,hb,hc],by rw [←aq p,ha,aq u]⟩

theorem nonreal (s : Radicals p K) (hi : p.imag = true) : ¬ Nonempty (K →ₐ[ℚ] ℝ) := by
  rintro ⟨φ⟩
  have x := congrArg φ s.rho
  have y := congrArg φ s.sigma
  simp only [map_pow,map_mul,map_add,map_sub,map_natCast,map_neg,Params.A,hi,
    ite_true,Int.cast_neg,Int.cast_natCast] at x y
  have w : 0 < p.D := by unfold Params.D; have := p.posB; positivity
  have q := p.posq
  have pos : 0 < (p.q:ℝ)*p.D := by positivity
  linarith only [x,y,pos,sq_nonneg (φ (s.b 2)),sq_nonneg (φ (s.b 3))]

theorem disc_est (s : PPW p K disc) :
    (disc:ℝ) = 256 * (p.q:ℝ)^2 * (p.D:ℝ)^3 / (count p.kind:ℝ)^2 ∧
    (p.q:ℝ)^2 * (p.D:ℝ)^3 ≤ disc ∧
    (disc:ℝ) ≤ 256 * (p.q:ℝ)^2 * (p.D:ℝ)^3 := by
  have sq : (p.A:ℝ)^2 = (p.q:ℝ)^2 := by unfold Params.A; split <;> simp
  rw [s.eq2,sq]
  have pos : 0 ≤ (p.q:ℝ)^2 * (p.D:ℝ)^3 := by positivity
  refine ⟨?_,?_,?_⟩ <;> cases p.kind <;> norm_num [count,coeff] <;> linarith only [pos]

/-- R3 Lemma 2. The relative index is the true additive group index.
    The index bound sharpens 256 to 16. The left and right inclusions
    are phrased elementwise using IsIntegral, with no coordinate assumptions
    on the element. Parameter recovery is the independent theorem recovery. -/
theorem lemmaTwo [CharZero K] (s : PPW p K disc) (rule : LatticeRule K) :
    CyclicQuartic K ∧
    (p.imag = false → ∀ φ : K →ₐ[ℚ] ℂ, ∀ x, (φ x).im = 0) ∧
    (p.imag = true → ¬ Nonempty (K →ₐ[ℚ] ℝ)) ∧
    finrank ℚ (IntermediateField.adjoin ℚ ({s.b 1} : Set K)) = 2 ∧
    (∀ L : IntermediateField ℚ K, finrank ℚ L = 2 →
      L = IntermediateField.adjoin ℚ ({s.b 1} : Set K)) ∧
    (∀ z : K, IsIntegral ℤ z → 4*z ∈ lattice s.b) ∧
    (∀ z : K, z ∈ lattice s.b → IsIntegral ℤ z) ∧
    let I := (lattice s.b).relIndex (ringInts K)
    I = count p.kind ∧ (∃ e : ℕ, I = 2^e) ∧ I ≤ 16 ∧ I ≤ 256 ∧
    (disc:ℝ) = 256 * (p.q:ℝ)^2 * (p.D:ℝ)^3 / (I:ℝ)^2 ∧
    (p.q:ℝ)^2 * (p.D:ℝ)^3 ≤ disc ∧
    (disc:ℝ) ≤ 256 * (p.q:ℝ)^2 * (p.D:ℝ)^3 := by
  let _ : FiniteDimensional ℚ K := Module.Finite.of_basis s.b
  have cyc : CyclicQuartic K :=
    ⟨by rw [Module.finrank_eq_card_basis s.b,Fintype.card_fin],s.cyclic,s.automorphisms⟩
  obtain ⟨deg,uni⟩ := quadratic cyc s.b s.one p.D s.root
  refine ⟨cyc,?_,nonreal s.toRadicals,deg,uni,?_,?_,?_⟩
  · intro hi
    apply s.real_iff.mpr
    simp [Params.A,hi,p.posq]
  · intro z hz
    apply upper s.b s.h p.kind s.hw z
    rw [s.ints]
    exact hz
  · intro z hz
    change z ∈ ringInts K
    rw [←s.ints]
    exact lower s.b s.h p.kind s.hw hz
  · have h : (lattice s.b).relIndex (ringInts K) = count p.kind :=
      s.ints ▸ index_eq s.b s.h p.kind s.hw rule
    dsimp only
    rw [h]
    refine ⟨rfl,?_,?_,?_,disc_est s⟩
    · cases p.kind
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨4,rfl⟩
      · exact ⟨4,rfl⟩
    · cases p.kind <;> decide
    · cases p.kind <;> decide

#print axioms classified
#print axioms nonreal
#print axioms recovery
#print axioms disc_est
#print axioms lemmaTwo
end
end LemmaTwo91
