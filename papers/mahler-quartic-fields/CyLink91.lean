import CyLink91Inf
import CyHeight91

/-! KAMUI-MAHLER-FULL-20261215-S91-R1. Paper R3, cyclic rows 2 and 3.
    PPW §2.2 with C = 1 supplies only the classical field data in PPW91.
    The lower and upper bounds and passage to sInf are derived below. -/
noncomputable section
namespace K91
variable {κ : Type*} {P : κ → Prop} {D : κ → ℝ} {heights : κ → Set ℝ} {imag : Bool}

theorem cyRealWindow91 {B q T : ℕ} {H : Set ℝ} (s : PPWChart91 B q false H)
    (hB : 1 ≤ B) (hq : OKq B q) (ht : 1 ≤ T) (hw : InWindow (cyR91 B) T q) :
    (q:ℝ) * cyR91 B ≤ 16 * sInf H ∧ sInf H ≤ 45 * (q:ℝ) * cyR91 B := by
  obtain ⟨a,b,hi⟩ := realConstruct91 (R := cyR91 B) (x := cyX91 B q) (y := cyY91 B q)
    hB hq rfl rfl rfl ht hw
  obtain ⟨lo,m⟩ := cyRealInf91 s hB hq a b
  exact ⟨lo,m.trans hi⟩

def cyBound91 (z : PPW91 P D heights imag) :
    CyBound P D (fun i => sInf (heights i)) imag where
  field := z.field
  kind B q hB hb hq := z.cyclic B q hB hb.1 hq
  inj B q b r hB hb hq ha hc hr he := cyParamInj91 z hB hb hq ha hc hr he
  disc B q hB hb hq := cyDiscBounds91 z hB hb hq
  realH e B q T hB hb hq ht hw := by
    subst imag
    obtain ⟨lo,hi⟩ := cyRealWindow91 (z.chart B q hB hb.1 hq) hB hq ht hw
    refine ⟨lo,hi.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
      (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)
  imagH e B q hB hb hq := by
    subst imag
    exact cyImagInf91 (z.chart B q hB hb.1 hq) hB hq

#print axioms cyRealWindow91
#print axioms cyBound91
#check cyBound91
end K91
