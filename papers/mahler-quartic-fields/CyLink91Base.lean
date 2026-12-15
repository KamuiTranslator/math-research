import Interface91
import CyHeight91Base
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Analysis.Complex.Basic

/-! KAMUI-MAHLER-FULL-20261215-S91-R1. Paper R3 §§2,4,5.
  PPW, arXiv:2510.00295v1 §2.2 pp.6-7, with C = 1 and A = ±q.
  We use the integral *basis* display on p.6, not an estimate for generators.
  The field representative is K, the map E is the distinguished complex embedding,
  and tau acts by (R,rho,sigma) ↦ (-R,sigma,-rho).
  Coordinates represent (a+bR+c rho+d sigma)/4. -/
noncomputable section
namespace K91
open Cyclic88
set_option maxHeartbeats 1500000

abbrev CyVec91 := ℤ × ℤ × ℤ × ℤ

def cyA91 (imag : Bool) (q : ℕ) : ℤ := if imag then -(q:ℤ) else q
def cyR91 (B : ℕ) := Real.sqrt ((B:ℝ)^2+1)
def cyX91 (B q : ℕ) := Real.sqrt ((q:ℝ)*(cyR91 B ^ 2 + B * cyR91 B))
def cyY91 (B q : ℕ) := Real.sqrt ((q:ℝ)*(cyR91 B ^ 2 - B * cyR91 B))

def cyCoeff91 (B : ℕ) (A : ℤ) : ℝ :=
  if (B^2+1)%2 = 0 then 256 else
  if B%2 = 1 then 64 else
  if (A+B)%4 = 3 then 16 else 1

def cyBasis91 (B : ℕ) (A : ℤ) (u v w z : ℤ) : CyVec91 :=
  if (B^2+1)%2 = 0 then (4*u,4*v,4*w,4*z) else
  if B%2 = 1 then (4*u+2*v,2*v,4*w,4*z) else
  if (A+B)%4 = 3 then (4*u+2*v,2*v,2*(w+z),2*(w-z)) else
    (4*u+2*v+w+z,2*v+w-z,w+z,if A%4=1 then w-z else z-w)

def cyMove91 (v : CyVec91) : CyVec91 := (v.1,-v.2.1,-v.2.2.2,v.2.2.1)

def cyEmbed91 (imag : Bool) (u v : ℝ) : ℂ :=
  if imag then ⟨u/4,v/4⟩ else ⟨(u+v)/4,0⟩

def cyFactor91 (z : ℂ) : ℝ := max 1 ‖z‖

def cyOrbit91 {K : Type} [Field K] [Algebra ℚ K]
    (E : K →ₐ[ℚ] ℂ) (tau : K ≃ₐ[ℚ] K) (z : K) : ℝ :=
  cyFactor91 (E z) * cyFactor91 (E (tau z)) *
    cyFactor91 (E (tau (tau z))) * cyFactor91 (E (tau (tau (tau z))))

/-- A PPW cyclic quartic representative with its conventional data. The last
    equality just defines the set of heights by all four complex embeddings,
    with integrality over ℤ and generation over ℚ in the field itself. -/
structure PPWChart91 (B q : ℕ) (imag : Bool) (H : Set ℝ) where
  K : Type
  [instField : Field K]
  [instAlg : Algebra ℚ K]
  E : K →ₐ[ℚ] ℂ
  tau : K ≃ₐ[ℚ] K
  quad : IntermediateField ℚ K
  proper : quad ≠ ⊤
  maximal : ∀ L : IntermediateField ℚ K, L ≠ ⊤ → L ≤ quad
  fixed : ∀ z, z ∈ quad ↔ tau (tau z) = z
  coord : CyVec91 → K
  unique : Function.Injective coord
  action : ∀ v, tau (coord v) = coord (cyMove91 v)
  embedding : ∀ a b c d : ℤ, E (coord (a,b,c,d)) =
    cyEmbed91 imag (a + b * cyR91 B) (c * cyX91 B q + d * cyY91 B q)
  integralBasis : ∀ z : K, IsIntegral ℤ z ↔
    ∃ u v w t : ℤ, z = coord (cyBasis91 B (cyA91 imag q) u v w t)
  heightDef : H = {h | ∃ z : K, IsIntegral ℤ z ∧
    IntermediateField.adjoin ℚ ({z} : Set K) = ⊤ ∧ h = cyOrbit91 E tau z}

attribute [instance] PPWChart91.instField PPWChart91.instAlg

/-- PPW §2.2, for κ the field isomorphism classes, P the cyclic quartic
    signature indexed by imag, D the absolute discriminant. No sieve or
    moving-window conditions occur in these inputs. -/
structure PPW91 {κ : Type*} (P : κ → Prop) (D : κ → ℝ) (heights : κ → Set ℝ)
    (imag : Bool) where
  field : ℕ × ℕ → κ
  cyclic : ∀ B q, 1 ≤ B → Box90.free (B^2+1) → OKq B q → P (field (B,q))
  uniqueParam : ∀ B q b r, 1 ≤ B → Box90.free (B^2+1) → OKq B q →
    1 ≤ b → Box90.free (b^2+1) → OKq b r → field (B,q) = field (b,r) →
    cyA91 imag q = cyA91 imag r ∧ B = b
  discriminant : ∀ B q, 1 ≤ B → Box90.free (B^2+1) → OKq B q →
    D (field (B,q)) = cyCoeff91 B (cyA91 imag q) *
      ((cyA91 imag q:ℤ):ℝ)^2 * ((B:ℝ)^2+1)^3
  chart : ∀ B q, 1 ≤ B → Box90.free (B^2+1) → OKq B q →
    PPWChart91 B q imag (heights (field (B,q)))

/-- The integral candidate a+bR+rho in each of the five bases. -/
theorem cyIntegralCandidate91 (B : ℕ) (A a b : ℤ) :
    ∃ u v w z : ℤ, cyBasis91 B A u v w z = (4*a,4*b,4,0) := by
  unfold cyBasis91
  by_cases h : (B^2+1)%2 = 0
  · exact ⟨a,b,1,0,by simp [h]⟩
  by_cases k : B%2 = 1
  · exact ⟨a-b,2*b,1,0,by simp [h,k]; omega⟩
  by_cases j : (A+B)%4 = 3
  · exact ⟨a-b,2*b,1,1,by simp [h,k,j]; omega⟩
  exact ⟨a-b-1,2*b,2,2,by simp [h,k,j]; omega⟩

variable {B q : ℕ} {imag : Bool} {H : Set ℝ}

theorem cyPrimitive91 (s : PPWChart91 B q imag H) (a b c d : ℤ) :
    IntermediateField.adjoin ℚ ({s.coord (a,b,c,d)} : Set s.K) = ⊤ ↔ c ≠ 0 ∨ d ≠ 0 := by
  have gm (z : s.K) : IntermediateField.adjoin ℚ ({z} : Set s.K) = ⊤ ↔ z ∉ s.quad := by
    constructor
    · intro ht hz
      have sub : IntermediateField.adjoin ℚ ({z} : Set s.K) ≤ s.quad :=
        IntermediateField.adjoin_simple_le_iff.mpr hz
      rw [ht] at sub
      exact s.proper (top_unique sub)
    · intro hn
      by_contra hm
      exact hn (s.maximal _ hm (IntermediateField.mem_adjoin_simple_self ℚ z))
  rw [gm]
  change (¬s.coord (a,b,c,d) ∈ s.quad) ↔ _
  rw [s.fixed,s.action,s.action,s.unique.eq_iff]
  simp [cyMove91]
  constructor <;> intro <;> omega

theorem cyRealFactor91 (u v : ℝ) : cyFactor91 (cyEmbed91 false u v) = ht4 (u+v) := by
  simp only [cyFactor91,cyEmbed91,Bool.false_eq_true,ite_false,Complex.norm_def,
    Complex.normSq_apply,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,←pow_two,Real.sqrt_sq_eq_abs,ht4]
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<4)]

theorem cyImagFactor91 (u v : ℝ) : cyFactor91 (cyEmbed91 true u v) = imHt4 u v := by
  simp only [cyFactor91,cyEmbed91,ite_true,Complex.norm_def,Complex.normSq_apply,
    ←pow_two,imHt4]

theorem cyOrbitFormula91 (s : PPWChart91 B q imag H) (a b c d : ℤ) :
    cyOrbit91 s.E s.tau (s.coord (a,b,c,d)) =
      if imag then imMeasure4 (cyR91 B) (cyX91 B q) (cyY91 B q) a b c d
      else measure4 (cyR91 B) (cyX91 B q) (cyY91 B q) a b c d := by
  cases imag
  · simp only [cyOrbit91,s.action,cyMove91,s.embedding,cyRealFactor91,
      Bool.false_eq_true,ite_false,measure4]
    push_cast
    ring_nf
  · simp only [cyOrbit91,s.action,cyMove91,s.embedding,cyImagFactor91,
      ite_true,imMeasure4]
    push_cast
    ring_nf

/-- Combined coordinate statement; both directions use actual IsIntegral and
    adjoin. No primitive-element or extremal-height condition is an input. -/
theorem cyHeightIff91 (s : PPWChart91 B q imag H) (h : ℝ) :
    h ∈ H ↔ ∃ a b c d : ℤ,
      (∃ u v w t : ℤ, cyBasis91 B (cyA91 imag q) u v w t = (a,b,c,d)) ∧
      (c ≠ 0 ∨ d ≠ 0) ∧
      h = (if imag then imMeasure4 (cyR91 B) (cyX91 B q) (cyY91 B q) a b c d
        else measure4 (cyR91 B) (cyX91 B q) (cyY91 B q) a b c d) := by
  rw [s.heightDef]
  constructor
  · rintro ⟨z,hz,hp,hh⟩
    obtain ⟨u,v,w,t,rfl⟩ := (s.integralBasis z).mp hz
    obtain ⟨a,b,c,d,e⟩ : ∃ a b c d, cyBasis91 B (cyA91 imag q) u v w t = (a,b,c,d) :=
      ⟨_,_,_,_,rfl⟩
    rw [e] at hp hh
    exact ⟨a,b,c,d,⟨u,v,w,t,e⟩,(cyPrimitive91 s a b c d).mp hp,
      hh.trans (cyOrbitFormula91 s a b c d)⟩
  · rintro ⟨a,b,c,d,⟨u,v,w,t,e⟩,hp,hh⟩
    exact ⟨s.coord (a,b,c,d),(s.integralBasis _).mpr ⟨u,v,w,t,by rw [e]⟩,
      (cyPrimitive91 s a b c d).mpr hp,hh.trans (cyOrbitFormula91 s a b c d).symm⟩

theorem cyCandidate91 (s : PPWChart91 B q imag H) (a b : ℤ) :
    (if imag then imMeasure4 (cyR91 B) (cyX91 B q) (cyY91 B q) ((4*a:ℤ):ℝ) (4*b) 4 0
      else measure4 (cyR91 B) (cyX91 B q) (cyY91 B q) ((4*a:ℤ):ℝ) (4*b) 4 0) ∈ H :=
  (cyHeightIff91 s _).mpr
    ⟨4*a,4*b,4,0,cyIntegralCandidate91 B _ a b,Or.inl (by norm_num),rfl⟩

theorem cyCoeffBounds91 (B : ℕ) (A : ℤ) :
    1 ≤ cyCoeff91 B A ∧ cyCoeff91 B A ≤ 256 := by
  unfold cyCoeff91
  split_ifs <;> norm_num

variable {κ : Type*} {P : κ → Prop} {D : κ → ℝ} {heights : κ → Set ℝ}
theorem cyDiscBounds91 (z : PPW91 P D heights imag) (hB : 1 ≤ B) (hb : OKB B) (hq : OKq B q) :
    (q:ℝ)^2*((B:ℝ)^2+1)^3 ≤ 256 * D (z.field (B,q)) ∧
    D (z.field (B,q)) ≤ 256 * (q:ℝ)^2*((B:ℝ)^2+1)^3 := by
  have ha : ((cyA91 imag q:ℤ):ℝ)^2 = (q:ℝ)^2 := by cases imag <;> simp [cyA91]
  rw [z.discriminant B q hB hb.1 hq,ha]
  obtain ⟨cl,ch⟩ := cyCoeffBounds91 B (cyA91 imag q)
  have nn : 0 ≤ (q:ℝ)^2*((B:ℝ)^2+1)^3 := by positivity
  constructor
  · linarith only [nn,mul_le_mul_of_nonneg_right cl nn]
  · linarith only [mul_le_mul_of_nonneg_right ch nn]

theorem cyParamInj91 (z : PPW91 P D heights imag) {b r : ℕ}
    (hB : 1 ≤ B) (hb : OKB B) (hq : OKq B q)
    (ha : 1 ≤ b) (hc : OKB b) (hr : OKq b r) (he : z.field (B,q) = z.field (b,r)) :
    (B,q) = (b,r) := by
  obtain ⟨e,rfl⟩ := z.uniqueParam B q b r hB hb.1 hq ha hc.1 hr he
  cases imag <;> simp [cyA91] at e <;> rw [e]

#print axioms cyOrbitFormula91
#print axioms cyHeightIff91
#print axioms cyCandidate91
#print axioms cyDiscBounds91
#print axioms cyParamInj91
#print axioms cyIntegralCandidate91
#print axioms cyPrimitive91
end K91
