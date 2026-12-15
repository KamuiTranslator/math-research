import CyLink91Base
import CyHeight91Lower

/-! KAMUI-MAHLER-FULL-20261215-S91-R1, paper R3 §§4-5.
    Passing from individual primitive integral elements to the infimum. -/
noncomputable section
namespace K91
open Cyclic88
variable {B q : ℕ} {H : Set ℝ}

theorem cyRealInf91 (s : PPWChart91 B q false H) (hB : 1 ≤ B) (hq : OKq B q)
    (a b : ℤ) :
    (q:ℝ) * cyR91 B ≤ 16 * sInf H ∧
    sInf H ≤ measure4 (cyR91 B) (cyX91 B q) (cyY91 B q) ((4*a:ℤ):ℝ) (4*b) 4 0 := by
  have lo : ∀ h ∈ H, (q:ℝ) * cyR91 B / 16 ≤ h := by
    intro h hh
    obtain ⟨u,v,w,t,_,hp,rfl⟩ := (cyHeightIff91 s h).mp hh
    exact realLower91 (R := cyR91 B) (x := cyX91 B q) (y := cyY91 B q)
      hB hq rfl rfl rfl u v w t hp
  have mem : measure4 (cyR91 B) (cyX91 B q) (cyY91 B q) ((4*a:ℤ):ℝ) (4*b) 4 0 ∈ H :=
    cyCandidate91 s a b
  have lower := le_csInf ⟨_,mem⟩ lo
  exact ⟨by linarith only [lower],csInf_le ⟨_,lo⟩ mem⟩

theorem cyImagInf91 (s : PPWChart91 B q true H) (hB : 1 ≤ B) (hq : OKq B q) :
    (q:ℝ)^2*((B:ℝ)^2+1) ≤ 256 * sInf H ∧
    sInf H ≤ 2 * (q:ℝ)^2*((B:ℝ)^2+1) := by
  have lo : ∀ h ∈ H, (q:ℝ)^2 * cyR91 B ^ 2 / 256 ≤ h := by
    intro h hh
    obtain ⟨u,v,w,t,_,hp,rfl⟩ := (cyHeightIff91 s h).mp hh
    exact imagLower91 (R := cyR91 B) (x := cyX91 B q) (y := cyY91 B q)
      hB hq rfl rfl rfl u v w t hp
  have mem : imMeasure4 (cyR91 B) (cyX91 B q) (cyY91 B q) 0 0 4 0 ∈ H := by
    simpa using cyCandidate91 s 0 0
  have lower := le_csInf ⟨_,mem⟩ lo
  have upper := (csInf_le ⟨_,lo⟩ mem).trans
    (imagUpper91 (R := cyR91 B) (x := cyX91 B q) (y := cyY91 B q)
      hB hq rfl rfl rfl)
  have rr : cyR91 B ^ 2 = (B:ℝ)^2+1 := Real.sq_sqrt (by positivity)
  rw [rr] at lower upper
  exact ⟨by linarith only [lower],upper⟩

#print axioms cyRealInf91
#print axioms cyImagInf91
end K91
