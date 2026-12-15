import CyHeight91Base

/-! KAMUI-MAHLER-FULL-20261215-S91-R1. R3 §4.1, moving interval estimate. -/
noncomputable section
namespace K91
set_option maxHeartbeats 2000000

/-- The one-sided approximation to the sum of the positive roots in an
    admissible moving interval. The count of squarefree q is separate. -/
theorem realWindow91 {T q : ℕ} {R x y : ℝ}
    (hr : 1 ≤ R) (hxy : 0 ≤ x+y) (h2 : (x+y)^2=2*(q:ℝ)*R*(R+1))
    (ht : 1 ≤ T) (hw : InWindow R T q) :
    ∃ b : ℕ, 1 ≤ (b:ℝ) ∧ (b:ℝ)^2 ≤ (q:ℝ) ∧ (q:ℝ) ≤ 3*(b:ℝ)^2 ∧
      0 ≤ x+y-2*b*R ∧ x+y-2*b*R < 1 := by
  obtain ⟨b,tb,_,lo,hi⟩ := hw
  have rp : 0 < R := by linarith
  have t : (T:ℝ) ≤ (b:ℝ) := by exact_mod_cast tb
  have b1 : 1 ≤ (b:ℝ) := by exact_mod_cast ht.trans tb
  have l : 1 ≤ 2*R/(R+1) := by rw [le_div_iff₀ (by positivity)]; linarith
  have u : 2*R/(R+1) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have br : (b:ℝ) ≤ b*R := by simpa using mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α:=ℝ) b)
  have short : (T:ℝ)/(100*R) ≤ (b:ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [t,br,b1]
  have id : (x+y)^2 - (2*b*R)^2 =
      ((q:ℝ)-2*R/(R+1)*(b:ℝ)^2)*(2*R*(R+1)) := by
    rw [h2]
    field_simp
  refine ⟨b,b1,?_,?_,?_,?_⟩
  · linarith only [lo,mul_le_mul_of_nonneg_right l (sq_nonneg (b:ℝ))]
  · nlinarith only [hi,short,b1,mul_le_mul_of_nonneg_right u (sq_nonneg (b:ℝ))]
  · have p : 0 < 2*R*(R+1) := by positivity
    by_contra! h
    have m := pow_le_pow_left₀ hxy (by linarith : x+y ≤ 2*b*R) 2
    linarith only [m,id,mul_pos (sub_pos.mpr lo) p]
  · have near : (x+y)^2 - (2*b*R)^2 ≤ T*(R+1)/50 := by
      rw [id]
      calc
        _ ≤ ((T:ℝ)/(100*R))*(2*R*(R+1)) :=
          mul_le_mul_of_nonneg_right (by linarith only [hi]) (by positivity)
        _ = T*(R+1)/50 := by field_simp; ring
    have cap : (T:ℝ)*(R+1)/50 ≤ b*R := by
      linarith only [t,br,b1,mul_le_mul_of_nonneg_right t rp.le]
    by_contra! h
    have m := pow_le_pow_left₀ (by positivity) (by linarith only [h] : 2*b*R+1 ≤ x+y) 2
    nlinarith only [m,near,cap,br,b1]

/-- Rounding the translate that controls the two small conjugates. -/
theorem nearest91 (z : ℝ) : ∃ a : ℤ, |(a:ℝ)-z| ≤ 1/2 := by
  refine ⟨⌊z+1/2⌋,abs_le.mpr ⟨?_,?_⟩⟩
  · linarith only [Int.lt_floor_add_one (z+1/2)]
  · linarith only [Int.floor_le (z+1/2)]

#print axioms realWindow91
#print axioms nearest91
end K91
