import Fields91

open Filter
noncomputable section
namespace K91
set_option maxHeartbeats 2000000

def measures (K : Subfield ℂ) : Set ℝ :=
  {m | ∃ x : K, IsIntegral ℤ x ∧ IntermediateField.adjoin ℚ ({x} : Set K) = ⊤ ∧
        ∃ _ : Fintype (K →+* ℂ), m = ∏ f : K →+* ℂ, max 1 ‖f x‖}

theorem actual_eq (K : Subfield ℂ) : actual K = measures K := by
  ext h
  simp only [actual, firstValues, measures, Set.mem_ofPred_eq, integralCompat, generatesCompat,
    Nine91.mahler, eq_comm (a := h)]

def counting (P : Subfield ℂ → Prop) (D : Disc)
    (l u : ℝ) (e : ℝ → ℝ) (c₀ c₁ : ℝ) : Prop :=
  ∀ t : ℝ, l ≤ t → t ≤ u → ∃ c : ℝ, 0 < c ∧
    ∀ᶠ Z : ℝ in atTop, ∃ S : Finset (Subfield ℂ), c * Z^(e t) ≤ (S.card : ℝ) ∧
      (∀ K ∈ S, ∀ L ∈ S, K ≠ L → ¬ Nonempty (↥K ≃+* ↥L)) ∧
      ∀ K ∈ S, P K ∧ (D K:ℝ) ≤ Z ∧ ∃ m : ℝ,
        IsLeast (measures K) m ∧ c₀ * (D K:ℝ)^t ≤ m ∧ m ≤ c₁ * (D K:ℝ)^t

theorem as_count {P : Subfield ℂ → Prop} {D : Disc} {l u c₀ c₁ : ℝ} {e : ℝ → ℝ}
    (normal : ∀ K, P K → ClosedUnderPlaces K)
    (r : conclusion P (rd D) actual l u e c₀ c₁) :
    counting P D l u e c₀ c₁ := by
  intro t ht hu
  obtain ⟨c,cp,large⟩ := r t ht hu
  refine ⟨c,cp,?_⟩
  filter_upwards [large] with Z h
  obtain ⟨S,sz,hs⟩ := h
  refine ⟨S,sz,?_,?_⟩
  · rintro K hk L hl ne ⟨iso⟩
    exact ne (normal_unique (normal K (hs K hk).1) (normal L (hs L hl).1) iso)
  · intro K hk
    rw [←actual_eq]
    exact hs K hk

/-- Theorem 1, with actual subfields of ℂ, explicit pairwise
    nonisomorphism and minima over all integral primitive elements. -/
theorem theorem1_fields {D : Disc} (z : Published D) :
    ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧
      counting (CyclicKind false) D (1/6) (1/3) (fun t => 1/12+t/2) c₀ c₁ ∧
      counting (CyclicKind false) D (1/3) (1/2) (fun t => (6*t-1)/4) c₀ c₁ ∧
      counting (CyclicKind true) D (1/3) 1 (fun t => t/2) c₀ c₁ ∧
      counting (BiKind false) D (1/6) (1/4) (fun t => (1-2*t)/4) c₀ c₁ ∧
      counting (BiKind false) D (1/4) (1/2) (fun _ => 1/4) c₀ c₁ ∧
      counting (BiKind true) D (1/4) 1 (fun _ => 1/4) c₀ c₁ := by
  obtain ⟨a,b,ap,bp,r,s,t,u,v,w⟩ := fields z
  exact ⟨a,b,ap,bp,as_count (fun _ h => h.1) r,as_count (fun _ h => h.1) s,
    as_count (fun _ h => h.1) t,as_count (fun _ h => h.1) u,as_count (fun _ h => h.1) v,
    as_count (fun _ h => h.1) w⟩

#print axioms theorem1_fields
#check theorem1_fields
end K91
end
