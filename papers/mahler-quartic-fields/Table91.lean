import Join91
import FirstLink91
import Attain90
import CyAttain91
import RealScale91
import ImagScale91
import BiScale91
import BiLink91

open Filter
noncomputable section
namespace K91
set_option maxHeartbeats 1800000

/-- The index type consists of field isomorphism classes. P and Q are the
    two cyclic signatures, U and V the two biquadratic signatures.
    D is absolute discriminant, H all integral-generator measures.
    Classical data from PPW Sections 2.1 and 2.2, including the choices
    of representatives, occur only in the inputs below. -/
structure Literature {κ : Type*} (P Q U V : κ → Prop) (D : κ → ℝ) (H : κ → Set ℝ) where
  disc_nonneg : ∀ i, 0 ≤ D i
  label : ℕ × ℕ → κ
  first : FirstData (Box90.Model.mk label P D H)
  realC : PPW91 P D H false
  imagC : PPW91 Q D H true
  realB₁ : BiPPW U D H .low
  realB₂ : BiPPW U D H .high
  imagB₁ : BiPPW V D H .neg
  imagB₂ : BiPPW V D H .mixed

variable {κ : Type*} {P Q U V : κ → Prop} {D : κ → ℝ} {H : κ → Set ℝ}

def attained (H : κ → Set ℝ) (P : κ → Prop) (i : κ) :=
  P i ∧ IsLeast (H i) (sInf (H i))

def cyFinal {im : Bool} (z : PPW91 P D H im) :
    CyBound (attained H P) D (fun i => sInf (H i)) im :=
  {cyBound91 z with kind := fun b q hb bk qk =>
    ⟨(cyBound91 z).kind b q hb bk qk, cyAttained91 z b q hb bk qk⟩}

theorem firstFinal (z : Literature P Q U V D H) {t : ℝ} (tl : 1/6 ≤ t) (th : t ≤ 1/3) :
    Hit (attained H P) D (fun i => sInf (H i)) t (1/12+t/2) firstA := by
  have p := firstPPW z.first
  let m' : Box90.Model κ := ⟨z.label,attained H P,D,H⟩
  have p' : Box90.PPWInput m' :=
    ⟨fun x hx => ⟨p.realCyclic x hx,Box90.minimum (Box90.fromPPW p) hx⟩,
      p.uniqueParam,p.discriminantFormula,p.integralBasis⟩
  exact firstHit p' tl th

/-- A single pair of comparison constants is used for all rows and exponents.
    Each count is of a finite set of distinct field labels. -/
def conclusion (P : κ → Prop) (D : κ → ℝ) (H : κ → Set ℝ)
    (l u : ℝ) (e : ℝ → ℝ) (c₀ c₁ : ℝ) : Prop :=
  ∀ t : ℝ, l ≤ t → t ≤ u → ∃ c : ℝ, 0 < c ∧
    ∀ᶠ Z : ℝ in atTop, ∃ S : Finset κ, c * Z^(e t) ≤ (S.card : ℝ) ∧
      ∀ i ∈ S, P i ∧ D i ≤ Z ∧ ∃ m : ℝ, IsLeast (H i) m ∧ c₀ * (D i)^t ≤ m ∧ m ≤ c₁ * (D i)^t

def Table (P Q U V : κ → Prop) (D : κ → ℝ) (H : κ → Set ℝ) : Prop :=
  ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧
    conclusion P D H (1/6) (1/3) (fun t => 1/12+t/2) c₀ c₁ ∧
    conclusion P D H (1/3) (1/2) (fun t => (6*t-1)/4) c₀ c₁ ∧
    conclusion Q D H (1/3) 1 (fun t => t/2) c₀ c₁ ∧
    conclusion U D H (1/6) (1/4) (fun t => (1-2*t)/4) c₀ c₁ ∧
    conclusion U D H (1/4) (1/2) (fun _ => 1/4) c₀ c₁ ∧
    conclusion V D H (1/4) 1 (fun _ => 1/4) c₀ c₁

theorem rowFinal {l u A : ℝ} {e : ℝ → ℝ} (ha : 0 < A)
    (r : Row (attained H P) D (fun i => sInf (H i)) l u e A) :
    conclusion P D H l u e A⁻¹ A := by
  intro t hl hu
  obtain ⟨c,hc,hw⟩ := r t hl hu
  refine ⟨c,hc,?_⟩
  filter_upwards [hw] with Z hz
  obtain ⟨S,sz,sel⟩ := hz
  refine ⟨S,sz,?_⟩
  intro i hi
  obtain ⟨⟨pi,least⟩,d,dm,md⟩ := sel i hi
  exact ⟨pi,d,_,least,(inv_mul_le_iff₀ ha).mpr dm,md⟩

theorem allRows (z : Literature P Q U V D H)
    (lr : BiBound (attained H U) D (fun i => sInf (H i)) .low)
    (hr : BiBound (attained H U) D (fun i => sInf (H i)) .high)
    (ng : BiBound (attained H V) D (fun i => sInf (H i)) .neg)
    (mx : BiBound (attained H V) D (fun i => sInf (H i)) .mixed) :
    Table P Q U V D H := by
  obtain ⟨a,ha,ra⟩ := realScale (cyFinal z.realC)
  obtain ⟨b,hb,rb⟩ := imagScale (cyFinal z.imagC)
  have ap : 0<a := by linarith
  have bp : 0<b := by linarith
  have i1 : Row (attained H P) D (fun i => sInf (H i)) (1/6) (1/3) (fun t => 1/12+t/2) firstA :=
    fun _ l u => firstFinal z l u
  have i2 : Row (attained H P) D (fun i => sInf (H i)) (1/3) (1/2) (fun t => (6*t-1)/4) (a^2) :=
    fun t l u => scaleHit ha (by linarith) (by linarith) (ra t l u)
  have i3 : Row (attained H Q) D (fun i => sInf (H i)) (1/3) 1 (fun t => t/2) (b^2) :=
    fun t l u => scaleHit hb (by linarith) u (rb t l u)
  have i4 : Row (attained H U) D (fun i => sInf (H i)) (1/6) (1/4) (fun t => (1-2*t)/4) (1000000000000^2) :=
    fun t l u => scaleHit (by norm_num) (by linarith) (by linarith) (biLowScale lr t l u)
  have i5 : Row (attained H U) D (fun i => sInf (H i)) (1/4) (1/2) (fun _ => 1/4) (1000000000000^2) :=
    fun t l u => scaleHit (by norm_num) (by linarith) (by linarith) (biHighScale hr t l u)
  have i6 : Row (attained H V) D (fun i => sInf (H i)) (1/4) (1/2) (fun _ => 1/4) (1000000000000^2) :=
    fun t l u => scaleHit (by norm_num) (by linarith) (by linarith) (biNegScale ng t l u)
  have i7 : Row (attained H V) D (fun i => sInf (H i)) (1/2) 1 (fun _ => 1/4) (1000000000000^2) :=
    fun t l u => scaleHit (by norm_num) (by linarith) u (biMixedScale mx t l u)
  obtain ⟨c,hc,r1,r2,r3,r4,r5,r6⟩ := merge_rows z.disc_nonneg (by norm_num [firstA,Box90.constant])
    (sq_pos_of_pos ap) (sq_pos_of_pos bp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    i1 i2 i3 i4 i5 i6 i7
  exact ⟨c⁻¹,c,inv_pos.mpr hc,hc,rowFinal hc r1,rowFinal hc r2,rowFinal hc r3,
    rowFinal hc r4,rowFinal hc r5,rowFinal hc r6⟩

#print axioms allRows
end K91
