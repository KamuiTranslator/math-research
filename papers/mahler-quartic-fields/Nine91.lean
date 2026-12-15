import Unified90b
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! KAMUI-MAHLER-FULL-20261215-S91-R1. Paper R3, section 7.
    Integral-basis arithmetic, positive radicals and normalized estimate.
    All coordinates below are numerators at denominator four. -/
namespace Nine91
open Cyclic88
noncomputable section
set_option maxHeartbeats 2200000

def g (B : ℕ) : ℤ := if B % 4 = 0 then 1 else 2
def R (B C : ℕ) : ℝ := Real.sqrt ((B:ℝ)^2 + (C:ℝ)^2)
def rho (B C : ℕ) : ℝ := Real.sqrt ((R B C)^2 + (B:ℝ)*R B C)
def sigma (B C : ℕ) : ℝ := Real.sqrt ((R B C)^2 - (B:ℝ)*R B C)

theorem g_cases (B : ℕ) : g B = 1 ∨ g B = 2 := by unfold g; split <;> simp

/-- The columns of four times the PPW basis for A=1, B=0 mod 4.
    In order, 1, (1+r)/2, (1+r+p+εs)/4, (1-r+p-εs)/4. -/
def quarter (ε a b c d : ℤ) : Prop :=
  ∃ x y z w : ℤ, a = 4*x+2*y+z+w ∧ b = 2*y+z-w ∧ c = z+w ∧ d = ε*(z-w)

/-- The other PPW basis, for B=2 mod 4.
    In order, 1, (1+r)/2, (p+s)/2, (p-s)/2. -/
def half (a b c d : ℤ) : Prop :=
  ∃ x y z w : ℤ, a = 4*x+2*y ∧ b = 2*y ∧ c = 2*z+2*w ∧ d = 2*z-2*w

def basis (B C : ℕ) (a b c d : ℤ) : Prop :=
  (B%4=0 ∧ ((C%4=1 ∧ quarter 1 a b c d) ∨ (C%4=3 ∧ quarter (-1) a b c d))) ∨
  (B%4=2 ∧ half a b c d)

theorem quarter_pos_iff (a b c d : ℤ) :
    quarter 1 a b c d ↔ a%2=b%2 ∧ b%2=c%2 ∧ c%2=d%2 ∧ (a-b-c+d)%4=0 := by
  constructor
  · rintro ⟨x,y,z,w,rfl,rfl,rfl,rfl⟩
    omega
  · intro h
    exact ⟨(a-b-c+d)/4,(b-d)/2,(c+d)/2,(c-d)/2,by omega⟩

theorem quarter_neg_iff (a b c d : ℤ) :
    quarter (-1) a b c d ↔ a%2=b%2 ∧ b%2=c%2 ∧ c%2=d%2 ∧ (a-b-c-d)%4=0 := by
  constructor
  · rintro ⟨x,y,z,w,rfl,rfl,rfl,rfl⟩
    omega
  · intro h
    exact ⟨(a-b-c-d)/4,(b+d)/2,(c-d)/2,(c+d)/2,by omega⟩

theorem half_iff (a b c d : ℤ) :
    half a b c d ↔ a%2=0 ∧ b%2=0 ∧ c%2=0 ∧ d%2=0 ∧ (a-b)%4=0 ∧ (c-d)%4=0 := by
  constructor
  · rintro ⟨x,y,z,w,rfl,rfl,rfl,rfl⟩
    omega
  · intro h
    exact ⟨(a-b)/4,b/2,(c+d)/4,(c-d)/4,by omega⟩

theorem basis_iff {B C : ℕ} (be : B%2=0) (co : C%2=1) (a b c d : ℤ) :
    basis B C a b c d ↔ ppw (g B) C a b c d := by
  unfold basis ppw g
  rw [quarter_pos_iff,quarter_neg_iff,half_iff]
  split <;> omega

theorem line_iff {B C : ℕ} (be : B%2=0) (co : C%2=1) (a k : ℤ) :
    basis B C a k k k ↔ g B ∣ k ∧ 4 ∣ a - (C:ℤ)*k := by
  rw [basis_iff be co]
  unfold ppw
  conv_rhs => rw [Int.dvd_iff_emod_eq_zero (a:=4), Int.sub_emod, Int.mul_emod]
  have c : (C:ℤ)%4=1 ∨ (C:ℤ)%4=3 := by omega
  rcases g_cases B with e|e <;> rw [e] <;>
    rcases c with f|f <;> rw [f] <;> omega

theorem radicals (B C : ℕ) :
    (R B C)^2=(B:ℝ)^2+(C:ℝ)^2 ∧ 0≤rho B C ∧ 0≤sigma B C ∧
      (rho B C)^2=(R B C)^2+(B:ℝ)*R B C ∧
      (sigma B C)^2=(R B C)^2-(B:ℝ)*R B C := by
  have dc : (R B C)^2=(B:ℝ)^2+(C:ℝ)^2 := Real.sq_sqrt (by positivity)
  have rp : 0≤R B C := Real.sqrt_nonneg _
  have bp : (0:ℝ)≤B := by positivity
  have br : (B:ℝ)≤R B C := by nlinarith [sq_nonneg (C:ℝ)]
  exact ⟨dc, Real.sqrt_nonneg _, Real.sqrt_nonneg _, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by nlinarith [mul_le_mul_of_nonneg_right br rp])⟩

def height (B C : ℕ) (a b c d : ℤ) : ℝ :=
  measure4 (R B C) (rho B C) (sigma B C) (a:ℝ) b c d

def H (B C : ℕ) : ℝ := height B C (g B*C+4) (g B) (g B) (g B)

def Value (B C : ℕ) (M : ℝ) : Prop :=
  let h := (g B:ℝ)
  let E := 2*R B C-(rho B C+sigma B C)
  let D := R B C-(C:ℝ)
  64*M=(4*h*R B C+4-h*E-h*D)*(h^2*(B:ℝ)^2-16+8*h*D) ∧
  0 ≤ h^3/16 - M/(R B C*(B:ℝ)^2) ∧
  h^3/16 - M/(R B C*(B:ℝ)^2) ≤ 2/(B:ℝ)^2

theorem coordinate {B C : ℕ} (bp : 4096≤B) (be : B%2=0) (co : C%2=1)
    (rg : 64*(B:ℝ)^2≤R B C) :
    basis B C (g B*C+4) (g B) (g B) (g B) ∧ g B≠0 ∧
    (∀ a b c d : ℤ, basis B C a b c d → (c≠0 ∨ d≠0) →
      (H B C < height B C a b c d ∨
       (H B C = height B C a b c d ∧ sameOrbit (g B) C a b c d))) ∧
    Value B C (H B C) := by
  obtain ⟨dc,p0,s0,pr,sr⟩ := radicals B C
  have br : (4096:ℝ)≤B := by exact_mod_cast bp
  have rp : 0<R B C := by nlinarith
  have bp' : (0:ℝ)<B := by linarith
  have dc' : (R B C)^2=(B:ℝ)^2+((C:ℤ):ℝ)^2 := by push_cast; exact dc
  obtain ⟨ok,nz,cmp,formula,lo,hi⟩ :=
    exactOrbitBound br rg (by omega : (0:ℤ)<C) dc' p0 s0 pr sr (g_cases B) (by omega)
  change 0 ≤ (g B:ℝ)^3 * R B C * (B:ℝ)^2 - 16 * H B C at lo
  change (g B:ℝ)^3 * R B C * (B:ℝ)^2 - 16 * H B C ≤ 32 * R B C at hi
  refine ⟨(basis_iff be co _ _ _ _).mpr ok,nz,
    fun a b c d h hd => cmp a b c d ((basis_iff be co _ _ _ _).mp h) hd,?_,?_,?_⟩
  · push_cast at formula
    unfold H height
    push_cast
    exact formula
  · field_simp
    linarith only [lo]
  · field_simp
    linarith only [hi]

#print axioms basis_iff
#print axioms line_iff
#print axioms radicals
#print axioms coordinate
#check coordinate
end
end Nine91
