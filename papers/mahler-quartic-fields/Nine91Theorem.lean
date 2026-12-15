import Nine91Emb
import Good90

/-! KAMUI-MAHLER-FULL-20261215-S91-R1.
Theorem 9 of the R3 paper, including the effective error and equality case.
The literature interface below uses PPW §2.2 / Hudson–Williams, A=1. -/
namespace Nine91
noncomputable section
set_option maxHeartbeats 2000000
variable {K : Type*} [Field K] [CharZero K]
variable {B C : ℕ}

def gamma (F : Data B C K) : K :=
  1 + (g B:K)/4 * ((C:K) + F.r + F.p + F.s)

theorem gamma_elt (F : Data B C K) :
    gamma F = elt F (g B*C+4) (g B) (g B) (g B) := by
  unfold gamma elt
  push_cast
  ring

theorem gamma_place (F : Data B C K) :
    F.place (gamma F) =
      1 + (g B:ℝ)/4 * ((C:ℝ) + R B C + rho B C + sigma B C) := by
  rw [gamma_elt,place_elt]
  push_cast
  ring

def measures (K : Type*) [Field K] [Fintype (K →+* ℂ)] : Set ℝ :=
  {m | ∃ z : K, Integral z ∧ Generates z ∧ mahler z=m}

theorem measures_iff [Fintype (K →+* ℂ)] (F : Data B C K)
    (bp : 0<B) (cp : 0<C) (m : ℝ) :
    m ∈ measures K ↔ ∃ a b c d : ℤ, basis B C a b c d ∧ (c≠0 ∨ d≠0) ∧
      height B C a b c d=m := by
  constructor
  · rintro ⟨z,ok,gen,rfl⟩
    obtain ⟨a,b,c,d,lat,rfl⟩ := (hw_iff F z).mp ((F.integers z).mp ok)
    exact ⟨a,b,c,d,lat,(generates_iff F bp cp _ _ _ _).mp gen,
      (mahler_elt F bp cp _ _ _ _).symm⟩
  · rintro ⟨a,b,c,d,lat,nz,rfl⟩
    exact ⟨elt F a b c d,(integral_iff F bp cp _ _ _ _).mpr lat,
      (generates_iff F bp cp _ _ _ _).mpr nz,mahler_elt F bp cp _ _ _ _⟩

/-- The entire field conclusion. The minimum ranges over *all* algebraic
    integers generating K. Signed uses actual field automorphisms. -/
def Result [Fintype (K →+* ℂ)] (F : Data B C K) : Prop :=
  Integral (gamma F) ∧ Generates (gamma F) ∧
  F.place (gamma F) = 1 + (g B:ℝ)/4 * ((C:ℝ) + R B C + rho B C + sigma B C) ∧
  IsLeast (measures K) (mahler (gamma F)) ∧
  (∀ z : K, Integral z → Generates z →
    (mahler z = mahler (gamma F) ↔ Signed z (gamma F))) ∧
  mahler (gamma F) = H B C ∧ Value B C (mahler (gamma F))

theorem minimum [Fintype (K →+* ℂ)] (F : Data B C K)
    (bp : 4096≤B) (be : B%2=0) (co : C%2=1) (rg : 64*(B:ℝ)^2≤R B C) :
    Result F := by
  have b0 : 0<B := by omega
  have c0 : 0<C := by omega
  obtain ⟨ok,nz,cmp,value⟩ := coordinate bp be co rg
  have ig : Integral (gamma F) := by
    rw [gamma_elt,integral_iff F b0 c0]
    exact ok
  have pg : Generates (gamma F) := by
    rw [gamma_elt,generates_iff F b0 c0]
    exact Or.inl nz
  have val : mahler (gamma F) = H B C := by
    rw [gamma_elt,mahler_elt F b0 c0]
    rfl
  refine ⟨ig,pg,gamma_place F,⟨⟨gamma F,ig,pg,rfl⟩,?_⟩,?_,val,val.symm ▸ value⟩
  · intro m hm
    obtain ⟨a,b,c,d,lat,nn,rfl⟩ := (measures_iff F b0 c0 m).mp hm
    rw [val]
    exact (cmp a b c d lat nn).elim (fun e => e.le) (fun e => e.1.le)
  · intro z iz pz
    refine ⟨?_,signed_height⟩
    obtain ⟨a,b,c,d,lat,rfl⟩ := (hw_iff F z).mp ((F.integers z).mp iz)
    intro eq
    rw [val,mahler_elt F b0 c0] at eq
    rcases cmp a b c d lat ((generates_iff F b0 c0 _ _ _ _).mp pz) with lt|same
    · exact (lt.ne eq.symm).elim
    · rw [gamma_elt]
      exact orbit_signed F b0 c0 same.2

/-- A citation supplied uniformly for the radical family. The field K is
    marked by a real embedding v and a generator p above the positive root.
    Data contains no extremal, height, coordinate or residue assumptions. -/
def PPW (K : Type*) [Field K] [CharZero K] : Prop :=
  ∀ B C : ℕ, 0<B → 0<C → B%2=0 → (B^2+C^2)%2=1 → Box90.free (B^2+C^2) →
  ∀ (v : K →+* ℝ) (p : K), Generates p → v p = rho B C →
  ∃ F : Data B C K, F.place=v ∧ F.p=p

theorem theorem9 (ppw : PPW K) (v : K →+* ℝ) (p : K)
    (gen : Generates p) (root : v p = rho B C)
    (bp : 4096≤B) (be : B%2=0) (co : C%2=1) (sf : Box90.free (B^2+C^2))
    (rg : 64*(B:ℝ)^2≤R B C) :
    ∃ F : Data B C K, F.place=v ∧ F.p=p ∧
      (letI := places F (by omega) (by omega); Result F) := by
  have odd : (B^2+C^2)%2=1 := by
    rw [Nat.add_mod,Nat.pow_mod,Nat.pow_mod C,be,co]
  obtain ⟨F,e,t⟩ := ppw B C (by omega) (by omega) be odd sf v p gen root
  refine ⟨F,e,t,?_⟩
  let := places F (by omega) (by omega)
  exact minimum F bp be co rg

#print axioms gamma_place
#print axioms measures_iff
#print axioms minimum
#print axioms theorem9
#check theorem9
#print Result
#print Value
#print PPW
#print Data
#print HW
#print Integral
#print Generates
#print mahler
#print measures
#print Signed
end
end Nine91
