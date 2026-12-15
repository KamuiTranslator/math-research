import Both91

/-! KAMUI-MAHLER-FULL-20261215-S91-R1. Concrete normal quartic fields
inside ℂ. Distinct such subfields cannot represent the same isomorphism class. -/
noncomputable section
namespace K91

/-- Every complex embedding of the field has image in the field. -/
def ClosedUnderPlaces (K : Subfield ℂ) : Prop :=
  ∀ (f : K →+* ℂ) (x : K), f x ∈ K

/-- Totally imaginary means there is no real embedding. Totally real means
every complex embedding takes only real values. -/
def quarticSignature91 (imag : Bool) (K : Subfield ℂ) : Prop :=
  if imag then IsEmpty (K →+* ℝ) else ∀ (f : K →+* ℂ) (x : K), (f x).im = 0

def CyclicKind (imag : Bool) (K : Subfield ℂ) : Prop :=
  ClosedUnderPlaces K ∧ Module.finrank ℚ K = 4 ∧ Nat.card (K ≃+* K) = 4 ∧
    IsCyclic (K ≃+* K) ∧ quarticSignature91 imag K

/-- The noncyclic group of order four is the Klein four group. -/
def BiKind (imag : Bool) (K : Subfield ℂ) : Prop :=
  ClosedUnderPlaces K ∧ Module.finrank ℚ K = 4 ∧ Nat.card (K ≃+* K) = 4 ∧
    ¬ IsCyclic (K ≃+* K) ∧ quarticSignature91 imag K

private theorem place_le91 {K L : Subfield ℂ} (g : ClosedUnderPlaces L)
    (e : K ≃+* L) : K ≤ L := by
  intro x hx
  have a := g (K.subtype.comp e.symm.toRingHom) (e ⟨x,hx⟩)
  change ((e.symm (e ⟨x,hx⟩) : K) : ℂ) ∈ L at a
  rw [e.symm_apply_apply] at a
  exact a

/-- Compose the inclusion into ℂ with each direction of the isomorphism. -/
theorem normal_unique {K L : Subfield ℂ} (h : ClosedUnderPlaces K)
    (g : ClosedUnderPlaces L) (e : K ≃+* L) : K = L :=
  le_antisymm (place_le91 g e) (place_le91 h e.symm)

#print CyclicKind
#print BiKind
#print quarticSignature91
#check normal_unique
#print axioms normal_unique
end K91
