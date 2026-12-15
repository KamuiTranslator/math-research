import TheoremOne91
import TheoremNine91
import PropThree91
import Lattice91

noncomputable section
namespace K91
variable {B q : ℕ} {H : Set ℝ} {im : Bool}

/-- Lemma 5 for each integral generator and both signatures. -/
theorem lemma5 (s : PPWChart91 B q im H) (hB : 1 ≤ B) (hq : OKq B q)
    (z : s.K) (hz : IsIntegral ℤ z)
    (hg : IntermediateField.adjoin ℚ ({z} : Set s.K) = ⊤) :
    let _ := cyPlaces91 s
    (if im then (q:ℝ)^2*((B:ℝ)^2+1)/256 else (q:ℝ)*cyR91 B/16) ≤
      ∏ f : s.K →+* ℂ, max 1 ‖f z‖ := by
  let _ := cyPlaces91 s
  have hz' : (∏ f : s.K →+* ℂ, max 1 ‖f z‖) ∈ H :=
    (Set.ext_iff.mp (cyFullHeights91 s) _).mpr ⟨z,hz,hg,rfl⟩
  obtain ⟨u,v,w,t,_,hp,e⟩ := (cyHeightIff91 s _).mp hz'
  dsimp only
  rw [e]
  split
  · have hr : cyR91 B ^ 2 = (B:ℝ)^2+1 := Real.sq_sqrt (by positivity)
    have l := imagLower91 (R := cyR91 B) (x := cyX91 B q) (y := cyY91 B q)
      hB hq rfl rfl rfl u v w t hp
    rwa [hr] at l
  · exact realLower91 (R := cyR91 B) (x := cyX91 B q) (y := cyY91 B q)
      hB hq rfl rfl rfl u v w t hp
end K91
end

#check K91.theorem1_fields
#check Nine91.theorem9_fields
#print axioms K91.theorem1_fields
#print axioms LemmaTwo91.lemma2
#print axioms LemmaTwo91.recovery
#print axioms PropThree91.proposition3
#print axioms Box90.uniform_box
#print axioms K91.lemma5
#print axioms GoodBReal91.many
#print axioms MoveReal91.lemma7
#print axioms Bi91.bi_real
#print axioms Nine91.theorem9_fields
#print K91.counting
#print K91.measures
#print K91.CyclicKind
#print K91.BiKind
#print K91.Published
#print K91.CyData
#print K91.BiData
#print Nine91.Full
#print Nine91.Primitive
#print Nine91.g
#print Nine91.PPW
#print Nine91.Data
