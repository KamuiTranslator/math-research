import Coords90
open Cyclic88 Finset
noncomputable section
namespace Box90
set_option maxHeartbeats 3500000
abbrev Vec := ℤ × ℤ × ℤ × ℤ

-- Coefficients of four times a linear combination of the PPW basis vectors, A = 1.
def basis (x : ℕ × ℕ) (u v w z : ℤ) : Vec :=
  if x.1%4=0 then
    (4*u+2*v+w+z,2*v+w-z,w+z,if x.2%4=1 then w-z else z-w)
  else (4*u+2*v,2*v,2*(w+z),2*(w-z))

lemma basis_iff {x : ℕ × ℕ} (e : admiss x) (a b c d : ℤ) :
    (∃ u v w z, basis x u v w z = (a,b,c,d)) ↔ integers x a b c d := by
  rw [coordinates e]
  have o := e.2.2.2.1
  unfold ppw step basis
  by_cases hb : x.1%4=0
  · simp only [hb,↓reduceIte,Prod.mk.injEq]
    by_cases hc : x.2%4=1
    · simp only [hc,↓reduceIte]
      constructor
      · rintro ⟨u,v,w,z,h⟩; simp only [true_and];omega
      · intro h;exact ⟨(a-b-c+d)/4,(b-d)/2,(c+d)/2,(c-d)/2,by omega⟩
    · simp only [hc,↓reduceIte]
      constructor
      · rintro ⟨u,v,w,z,h⟩; simp only [true_and];omega
      · intro h;exact ⟨(a-b-c-d)/4,(b+d)/2,(c-d)/2,(c+d)/2,by omega⟩
  · simp only [hb,↓reduceIte,Prod.mk.injEq]
    constructor
    · rintro ⟨u,v,w,z,h⟩; simp only [true_and];omega
    · intro h;exact ⟨(a-b)/4,b/2,(c+d)/4,(c-d)/4,by omega⟩

def trivialStab (v : Vec) :=
  move v ≠ v ∧ move (move v) ≠ v ∧ move (move (move v)) ≠ v

def embed (x : ℕ × ℕ) (v : Vec) : ℝ :=
  (v.1+v.2.1*rootD x+v.2.2.1*rho x+v.2.2.2*sigmaR x)/4

def orbitProduct (x : ℕ × ℕ) (v : Vec) : ℝ :=
  unitH (embed x v) * unitH (embed x (move v)) *
  unitH (embed x (move (move v))) * unitH (embed x (move (move (move v))))

theorem conjugates (v : Vec) : move (move (move (move v))) = v := by
  rcases v with ⟨a,b,c,d⟩
  simp [move]

theorem orbit_eq (x : ℕ × ℕ) (a b c d : ℤ) :
    orbitProduct x (a,b,c,d) =
      measure4 (rootD x) (rho x) (sigmaR x) (a:ℝ) b c d := by
  have e (v : ℝ) : unitH (v/4) = ht4 v := by
    unfold unitH ht4
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
  simp only [orbitProduct,move,embed,e,measure4]
  push_cast
  ring_nf

def basisHeights (x : ℕ × ℕ) : Set ℝ :=
  {H | ∃ u v w z : ℤ, trivialStab (basis x u v w z) ∧
      H=orbitProduct x (basis x u v w z)}

theorem heights_eq {x : ℕ × ℕ} (e : admiss x) : basisHeights x = heightsOf x := by
  ext H
  constructor
  · rintro ⟨u,v,w,z,ht,rfl⟩
    obtain ⟨a,b,c,d,f⟩ : ∃ a b c d, basis x u v w z = (a,b,c,d) :=
      ⟨_,_,_,_,rfl⟩
    rw [f] at ht ⊢
    exact ⟨a,b,c,d,(basis_iff e a b c d).mp ⟨u,v,w,z,f⟩,ht,orbit_eq x a b c d⟩
  · rintro ⟨a,b,c,d,hh,ht,rfl⟩
    obtain ⟨u,v,w,z,f⟩ := (basis_iff e a b c d).mpr hh
    exact ⟨u,v,w,z,by rw [f];exact ht,by rw [f,orbit_eq]⟩

-- Abstract field labels are isomorphism classes. Only PPW at A = +1, D odd, B even.
-- Heights are defined by integral-basis coefficients and the cyclic Galois action.
structure PPWInput {κ : Type*} (m : Model κ) : Prop where
  realCyclic : ∀ x, admiss x → m.typeOK (m.fieldOf x)
  uniqueParam : ∀ x w, admiss x → admiss w → m.fieldOf x=m.fieldOf w → x=w
  discriminantFormula : ∀ x, admiss x → m.disc (m.fieldOf x) =
    (if (1+x.1)%4=3 then 16 else 1)*(rad x:ℝ)^3
  integralBasis : ∀ x, admiss x → m.heights (m.fieldOf x)=basisHeights x

variable {κ : Type*} {m : Model κ}
theorem fromPPW (b : PPWInput m) : LatticeData m where
  kind := b.realCyclic
  same x w h g e := congrArg rad (b.uniqueParam x w h g e)
  index x h := by
    rw [b.discriminantFormula x h]
    have v : (if (1+x.1)%4=3 then (16:ℝ) else 1)*(rad x:ℝ)^3=discriminant x := by
      unfold discriminant
      simp only [(param h).2.2,ite_not]
    rw [v]
    exact specialize.index x h
  scaled x h R p s v H hx := by
    rw [b.integralBasis x h,heights_eq h] at hx
    exact specialize.scaled x h R p s v H hx
  integral x h R p s v a := by
    rw [b.integralBasis x h,heights_eq h]
    exact specialize.integral x h R p s v a

theorem firstRowPPW (b : PPWInput m) :
    ∃ Z₀ : ℝ, 0<Z₀ ∧ ∀ t : ℝ, 1/6≤t → t≤1/3 → ∀ Z : ℝ, Z₀≤Z →
      ∃ T : Finset κ, Z^(1/12+t/2) ≤ (constant*32*1152)*T.card ∧
      ∀ i∈T, target m Z t i := firstRow (fromPPW b)

theorem firstRowCoordinates :
    ∃ Z₀ : ℝ, 0<Z₀ ∧ ∀ t : ℝ, 1/6≤t → t≤1/3 → ∀ Z : ℝ, Z₀≤Z →
      ∃ T : Finset (ℕ × ℕ), Z^(1/12+t/2) ≤ (constant*32*1152)*T.card ∧
      ∀ i∈T, target ppwModel Z t i := firstRow specialize

#print axioms basis_iff
#print axioms conjugates
#print axioms heights_eq
#print axioms fromPPW
#print axioms firstRowPPW
#print axioms firstRowCoordinates
#check firstRowPPW
end Box90
