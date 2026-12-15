import Transport91

noncomputable section
namespace Nine91
set_option maxHeartbeats 1800000

def Primitive {K : Type} [Field K] [Algebra ℚ K] (x : K) : Prop :=
  IsIntegral ℤ x ∧ IntermediateField.adjoin ℚ ({x} : Set K) = ⊤

def Full {K : Type} [Field K] [Algebra ℚ K] [Fintype (K →+* ℂ)] (x : K) : Prop :=
  Primitive x ∧
  IsLeast {m : ℝ | ∃ y : K, Primitive y ∧ mahler y = m} (mahler x) ∧
  ∀ y : K, Primitive y → (mahler y = mahler x ↔ ∃ t : K ≃+* K, t y = x ∨ t y = -x)

theorem full {B C : ℕ} {K : Type} [Field K] [CharZero K] [Algebra ℚ K]
    [Fintype (K →+* ℂ)] {F : Data B C K} (h : Result F) : Full (gamma F) := by
  unfold Full Primitive
  simp only [← K91.integralCompat,← K91.generatesCompat]
  refine ⟨⟨h.1,h.2.1⟩,?_,fun y p => h.2.2.2.2.1 y p.1 p.2⟩
  simpa only [measures,and_assoc] using h.2.2.2.1

/-- Theorem 9 on the subfield ℚ(ρ) in ℝ. The numerical threshold
    and the error constant do not depend on C. -/
theorem theorem9_fields {B C : ℕ} (ppw : PPW (Radical B C))
    (bp : 4096 ≤ B) (be : B%2=0) (co : C%2=1) (sf : Squarefree (B^2+C^2))
    (rg : 64*(B:ℝ)^2 ≤ R B C) :
    ∃ _ : Fintype (↥(Radical B C) →+* ℂ), ∃ x : Radical B C,
      (x:ℝ) = 1 + (g B:ℝ)/4 * ((C:ℝ) + R B C + rho B C + sigma B C) ∧
      Full x ∧
      0 ≤ (g B:ℝ)^3/16 - mahler x/(R B C*(B:ℝ)^2) ∧
      (g B:ℝ)^3/16 - mahler x/(R B C*(B:ℝ)^2) ≤ 2/(B:ℝ)^2 := by
  have fs : Box90.free (B^2+C^2) := fun d hd => Nat.isUnit_iff.mp (sf d (by rwa [← sq]))
  obtain ⟨F,e,_,h⟩ := radical_theorem9 ppw bp be co fs rg
  let _ := places F (by omega) (by omega)
  change Result F at h
  refine ⟨inferInstance,gamma F,?_,full h,h.2.2.2.2.2.2.2⟩
  have u := h.2.2.1
  rw [e] at u
  exact u

#print axioms theorem9_fields
#check theorem9_fields
end Nine91
end
