import Transport91
import Normal91

/-! Input to the field version of Theorem 1. D denotes absolute discriminant.
The only conditions on D are the published formulae on the relevant families.
Heights are computed from the fields, not supplied as part of these data. -/
noncomputable section
namespace K91
set_option maxHeartbeats 1700000
abbrev Disc := Subfield ℂ → ℕ
def rd (D : Disc) (K : Subfield ℂ) : ℝ := D K
def actual (K : Subfield ℂ) : Set ℝ := firstValues K

structure CyData (D : Disc) (im : Bool) where
  field : ℕ × ℕ → Subfield ℂ
  cyclic : ∀ B q, 1 ≤ B → Box90.free (B^2+1) → OKq B q → CyclicKind im (field (B,q))
  uniqueParam : ∀ B q b r, 1 ≤ B → Box90.free (B^2+1) → OKq B q →
    1 ≤ b → Box90.free (b^2+1) → OKq b r → field (B,q) = field (b,r) →
    cyA91 im q = cyA91 im r ∧ B = b
  discriminant : ∀ B q, 1 ≤ B → Box90.free (B^2+1) → OKq B q →
    rd D (field (B,q)) = cyCoeff91 B (cyA91 im q) *
      ((cyA91 im q:ℤ):ℝ)^2 * ((B:ℝ)^2+1)^3
  representative : ∀ B q, 1 ≤ B → Box90.free (B^2+1) → OKq B q →
    ∃ H : Set ℝ, ∃ s : PPWChart91 B q im H, Nonempty (s.K ≃+* ↥(field (B,q)))

structure BiData (D : Disc) (im : Bool) (s : Shape) where
  field : ℕ → ℕ → ℕ → Subfield ℂ
  quad : Subfield ℂ → Finset ℕ
  classify : ∀ A B C : ℕ, 1 < A → A < B → B < C →
    Squarefree A → Squarefree B → Squarefree C → A*B=C*(A.gcd B)^2 →
    BiKind im (field A B C) ∧ quad (field A B C) = {A,B,C} ∧
    (∃ k : ℝ, (k = 1 ∨ k = 16 ∨ k = 64) ∧ rd D (field A B C) = k*A*B*C) ∧
    (∃ F : BiFrame ↥(field A B C), F.Placed s A B C)

structure Published (D : Disc) where
  label : ℕ × ℕ → Subfield ℂ
  raw : ∀ x, Box90.admiss x → Nonempty (Nine91.Data x.1 x.2 ↥(label x))
  sig : ∀ x, Box90.admiss x → CyclicKind false (label x)
  uniq : ∀ x w, Box90.admiss x → Box90.admiss w → label x=label w → x=w
  disc : ∀ x, Box90.admiss x → rd D (label x) =
      (if (1+x.1)%4=3 then 16 else 1)*(Box90.rad x:ℝ)^3
  realC : CyData D false
  imagC : CyData D true
  realB₁ : BiData D false .low
  realB₂ : BiData D false .high
  imagB₁ : BiData D true .neg
  imagB₂ : BiData D true .mixed

variable {D : Disc} {im : Bool} {s : Shape}

def cy_input (z : CyData D im) : PPW91 (CyclicKind im) (rd D) actual im where
  field := z.field
  cyclic := z.cyclic
  uniqueParam := z.uniqueParam
  discriminant := z.discriminant
  chart B q h f g := by
    apply Classical.choice
    obtain ⟨H,w,⟨e⟩⟩ := z.representative B q h f g
    have a : actual (z.field (B,q)) = H := cy_agrees w e
    rw [a]
    exact ⟨w⟩

def bi_input (z : BiData D im s) : BiPPW (BiKind im) (rd D) actual s where
  field := z.field
  quad := z.quad
  classify A B C ha ab bc sa sb sc eq := by
    obtain ⟨k,l,d,⟨F,p⟩⟩ := z.classify A B C ha ab bc sa sb sc eq
    exact ⟨k,l,d,_,_,_,F,p,bi_agrees F p ha ab bc⟩

def full_input (z : Published D) :
    Literature (CyclicKind false) (CyclicKind true) (BiKind false) (BiKind true) (rd D) actual where
  disc_nonneg _ := Nat.cast_nonneg _
  label := z.label
  first := firstDataOfFields z.label (CyclicKind false) (rd D) (fun K => ↥K) z.raw z.sig z.uniq z.disc
  realC := cy_input z.realC
  imagC := cy_input z.imagC
  realB₁ := bi_input z.realB₁
  realB₂ := bi_input z.realB₂
  imagB₁ := bi_input z.imagB₁
  imagB₂ := bi_input z.imagB₂

theorem fields (z : Published D) :
    Table (CyclicKind false) (CyclicKind true) (BiKind false) (BiKind true) (rd D) actual :=
  theorem1 (full_input z)

#print axioms fields
end K91
end
