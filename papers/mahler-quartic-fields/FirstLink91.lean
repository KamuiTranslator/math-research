import PPW90
import Nine91Field
import Nine91Emb
import Nine91Theorem

/-! KAMUI-MAHLER-FULL-20261215-S91-R1, R3 §§2–3.
    The real cyclic row at A = 1, even B, odd C. The field representatives
    supply the raw integral basis. Both directions of the height-set
    comparison are proved here using the actual complex embeddings. -/

namespace K91
open Box90
noncomputable section
set_option maxHeartbeats 1000000

/-- The product over all complex embeddings for every integral generator.
    Finiteness of the set of embeddings is witnessed below by the four places. -/
def firstValues (K : Type*) [Field K] : Set ℝ :=
  {H | ∃ z : K, Nine91.Integral z ∧ Nine91.Generates z ∧
    ∃ t : Fintype (K →+* ℂ), @Nine91.mahler K _ t z = H}

/-- For any enumeration of the complex embeddings these are exactly the
    heights in Theorem 9. The finite-set witness in firstValues is immaterial. -/
theorem firstValues_eq (K : Type*) [Field K] [t : Fintype (K →+* ℂ)] :
    firstValues K = Nine91.measures K := by
  ext H
  constructor
  · rintro ⟨z,hz,gen,u,hu⟩
    have e : u = t := Subsingleton.elim _ _
    subst u
    exact ⟨z,hz,gen,hu⟩
  · rintro ⟨z,hz,gen,ht⟩
    exact ⟨z,hz,gen,t,ht⟩

variable {x : ℕ × ℕ} {K : Type*} [Field K] [CharZero K]

private theorem firstRoots (h : admiss x) :
    rootsFor x (Nine91.R x.1 x.2) (Nine91.rho x.1 x.2) (Nine91.sigma x.1 x.2) := by
  obtain ⟨r,p,s,rp,rs⟩ := Nine91.radicals x.1 x.2
  refine ⟨(Nine91.radical_pos h.1 h.2.2.1).1,?_,p,s,rp,rs⟩
  unfold rad
  push_cast
  exact r

private theorem firstCoords (h : admiss x) (a b c d : ℤ) :
    Nine91.basis x.1 x.2 a b c d ↔ integers x a b c d := by
  rw [coordinates h,Nine91.basis_iff (Nat.dvd_iff_mod_eq_zero.mp h.2.1) h.2.2.2.1]
  rfl

theorem firstBasisHeights (h : admiss x) (F : Nine91.Data x.1 x.2 K) :
    firstValues K = basisHeights x := by
  have bp := h.1
  have cp := h.2.2.1
  obtain ⟨r,p,s⟩ := roots_eq (firstRoots h)
  let _ := Nine91.places F bp cp
  rw [firstValues_eq,heights_eq h]
  ext H
  rw [Nine91.measures_iff F bp cp]
  constructor
  · rintro ⟨a,b,c,d,ok,gen,rfl⟩
    refine ⟨a,b,c,d,(firstCoords h a b c d).mp ok,(prim a b c d).mpr gen,?_⟩
    rw [r,p,s]
    rfl
  · rintro ⟨a,b,c,d,ok,gen,rfl⟩
    refine ⟨a,b,c,d,(firstCoords h a b c d).mpr ok,(prim a b c d).mp gen,?_⟩
    rw [r,p,s]
    rfl

variable {κ : Type*} {m : Model κ}

/-- Literature inputs on the field labels and the identification of each
    label's height function with the defining product on a representative. -/
structure FirstData (m : Model κ) : Prop where
  realCyclic : ∀ x, admiss x → m.typeOK (m.fieldOf x)
  uniqueParam : ∀ x w, admiss x → admiss w → m.fieldOf x=m.fieldOf w → x=w
  discriminantFormula : ∀ x, admiss x → m.disc (m.fieldOf x) =
    (if (1+x.1)%4=3 then 16 else 1)*(rad x:ℝ)^3
  representative : ∀ x, admiss x →
    ∃ (L : Type) (_ : Field L) (_ : CharZero L),
      Nonempty (Nine91.Data x.1 x.2 L) ∧ m.heights (m.fieldOf x) = firstValues L

theorem firstPPW (F : FirstData m) : PPWInput m where
  realCyclic := F.realCyclic
  uniqueParam := F.uniqueParam
  discriminantFormula := F.discriminantFormula
  integralBasis x h := by
    obtain ⟨L,_,_,⟨f⟩,e⟩ := F.representative x h
    exact e.trans (firstBasisHeights h f)

/-- Label each isomorphism class by a representative field. -/
def firstModel (label : ℕ × ℕ → κ) (kind : κ → Prop) (D : κ → ℝ)
    (L : κ → Type) [∀ i, Field (L i)] : Model κ :=
  ⟨label,kind,D,fun i => firstValues (L i)⟩

/-- For this model the identification in FirstData is reflexive. No hypotheses
    about the numerical heights, the coordinate lattice or its stabilizers. -/
theorem firstDataOfFields (label : ℕ × ℕ → κ) (kind : κ → Prop) (D : κ → ℝ)
    (L : κ → Type) [∀ i, Field (L i)] [∀ i, CharZero (L i)]
    (data : ∀ x, admiss x → Nonempty (Nine91.Data x.1 x.2 (L (label x))))
    (sig : ∀ x, admiss x → kind (label x))
    (uniq : ∀ x w, admiss x → admiss w → label x = label w → x=w)
    (disc : ∀ x, admiss x → D (label x) =
      (if (1+x.1)%4=3 then 16 else 1)*(rad x:ℝ)^3) :
    FirstData (firstModel label kind D L) where
  realCyclic := sig
  uniqueParam := uniq
  discriminantFormula := disc
  representative x h := ⟨L (label x),inferInstance,inferInstance,data x h,rfl⟩

/-- A family whose given generators have the positive radical as image
    requires only the same PPW integral-basis interface as Theorem 9. -/
theorem firstDataOfPPW (label : ℕ × ℕ → κ) (kind : κ → Prop) (D : κ → ℝ)
    (L : κ → Type) [∀ i, Field (L i)] [∀ i, CharZero (L i)]
    (raw : ∀ x, admiss x → Nine91.PPW (L (label x)))
    (marked : ∀ x, admiss x →
      ∃ (v : L (label x) →+* ℝ) (p : L (label x)),
        Nine91.Generates p ∧ v p = Nine91.rho x.1 x.2)
    (sig : ∀ x, admiss x → kind (label x))
    (uniq : ∀ x w, admiss x → admiss w → label x = label w → x=w)
    (disc : ∀ x, admiss x → D (label x) =
      (if (1+x.1)%4=3 then 16 else 1)*(rad x:ℝ)^3) :
    FirstData (firstModel label kind D L) := by
  refine firstDataOfFields label kind D L ?_ sig uniq disc
  intro x h
  obtain ⟨v,p,g,r⟩ := marked x h
  obtain ⟨F,_,_⟩ := raw x h x.1 x.2 h.1 h.2.2.1
    (Nat.dvd_iff_mod_eq_zero.mp h.2.1) (param h).1 h.2.2.2.2 v p g r
  exact ⟨F⟩

#print axioms firstValues_eq
#print axioms firstBasisHeights
#print axioms firstPPW
#print axioms firstDataOfFields
#print axioms firstDataOfPPW
end
end K91
