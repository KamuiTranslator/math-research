import BiLink91

/-! KAMUI-MAHLER-FULL-20261215-S91-R1, R3 §6.
Finiteness below each height cutoff and attainment for all four biquadratic rows. -/
noncomputable section
namespace K91
namespace BiFrame
set_option maxHeartbeats 1500000

/-- The four signed sums of conjugates isolate the four coordinate terms. -/
private theorem boundSigns {a b c d : ℂ} {H : ℝ} (small : signs a b c d ≤ H) :
    ‖4*a‖ ≤ 4*H ∧ ‖4*b‖ ≤ 4*H ∧ ‖4*c‖ ≤ 4*H ∧ ‖4*d‖ ≤ 4*H := by
  let u := a+b+c+d
  let v := a+b-c-d
  let w := a-b+c-d
  let t := a-b-c+d
  let m := fun x : ℂ => max 1 ‖x‖
  have lower (x : ℂ) : 1 ≤ m x := le_max_left _ _
  have pos (x : ℂ) : 0 ≤ m x := zero_le_one.trans (lower x)
  have uv := one_le_mul_of_one_le_of_one_le (lower u) (lower v)
  have wt := one_le_mul_of_one_le_of_one_le (lower w) (lower t)
  have pair₁ : m u * m v ≤ H :=
    (le_mul_of_one_le_right (zero_le_one.trans uv) wt).trans small
  have pair₂ : m w * m t ≤ H :=
    (le_mul_of_one_le_left (zero_le_one.trans wt) uv).trans small
  have hu : ‖u‖ ≤ H :=
    (le_max_right _ _).trans ((le_mul_of_one_le_right (pos u) (lower v)).trans pair₁)
  have hv : ‖v‖ ≤ H :=
    (le_max_right _ _).trans ((le_mul_of_one_le_left (pos v) (lower u)).trans pair₁)
  have hw : ‖w‖ ≤ H :=
    (le_max_right _ _).trans ((le_mul_of_one_le_right (pos w) (lower t)).trans pair₂)
  have ht : ‖t‖ ≤ H :=
    (le_max_right _ _).trans ((le_mul_of_one_le_left (pos t) (lower w)).trans pair₂)
  have add₁ := (norm_add_le u v).trans (add_le_add hu hv)
  have add₂ := (norm_add_le w t).trans (add_le_add hw ht)
  have sub₁ := (norm_sub_le u v).trans (add_le_add hu hv)
  have sub₂ := (norm_sub_le w t).trans (add_le_add hw ht)
  have e : H+H+(H+H)=4*H := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show 4*a=(u+v)+(w+t) by unfold u v w t; ring, ←e]
    exact (norm_add_le _ _).trans (add_le_add add₁ add₂)
  · rw [show 4*b=(u+v)-(w+t) by unfold u v w t; ring, ←e]
    exact (norm_sub_le _ _).trans (add_le_add add₁ add₂)
  · rw [show 4*c=(u-v)+(w-t) by unfold u v w t; ring, ←e]
    exact (norm_add_le _ _).trans (add_le_add sub₁ sub₂)
  · rw [show 4*d=(u-v)-(w-t) by unfold u v w t; ring, ←e]
    exact (norm_sub_le _ _).trans (add_le_add sub₁ sub₂)

private theorem rootNorm {n : ℕ} (hn : 0<n) (i : Bool) : 1 ≤ ‖root n i‖ := by
  have b : 1 ≤ Real.sqrt n := by
    have s := Real.sq_sqrt (by positivity : 0 ≤ (n:ℝ))
    have h : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n from hn)
    nlinarith [Real.sqrt_nonneg n]
  cases i <;> simpa [root,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg (n:ℝ))] using b

private theorem coord {r : ℂ} {i : ℤ} {H : ℝ} (h : 1 ≤ ‖r‖)
    (b : ‖4 * ((i:ℂ)/4 * r)‖ ≤ 4*H) :
    i ∈ Set.Icc ⌈-(4*H)⌉ ⌊4*H⌋ := by
  rw [show (4:ℂ) * ((i:ℂ)/4 * r) = (i:ℂ)*r by ring, norm_mul] at b
  have hb := (le_mul_of_one_le_right (norm_nonneg (i:ℂ)) h).trans b
  rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs] at hb
  exact ⟨Int.ceil_le.mpr (abs_le.mp hb).1, Int.le_floor.mpr (abs_le.mp hb).2⟩

variable {K : Type} [Field K] [CharZero K]
variable {F : BiFrame K} {s : Shape} {A B C : ℕ}

theorem finite_below (p : F.Placed s A B C) (ha : 0<A) (hb : 0<B) (hc : 0<C) (H : ℝ) :
    (F.values ∩ Set.Iic H).Finite := by
  let I : Set ℤ := Set.Icc ⌈-(4*H)⌉ ⌊4*H⌋
  let f := fun v : ℤ × ℤ × ℤ × ℤ =>
    F.measure (biLin F.x F.y F.z (v.1/4) (v.2.1/4) (v.2.2.1/4) (v.2.2.2/4))
  have fin : I.Finite := Set.finite_Icc _ _
  apply ((fin.prod (fin.prod (fin.prod fin))).image f).subset
  rintro u ⟨⟨t,ht,_,rfl⟩,h⟩
  obtain ⟨a,b,c,d,rfl⟩ := F.quarter ht
  rw [Set.mem_Iic,measure_lin,p.1,p.2.1,p.2.2] at h
  push_cast at h
  obtain ⟨aa,bb,cc,dd⟩ := boundSigns h
  have a₀ : a ∈ I := coord (r:=1) (by simp) (by simpa only [mul_one] using aa)
  exact ⟨(a,b,c,d), ⟨a₀,coord (rootNorm ha _) bb,coord (rootNorm hb _) cc,
    coord (rootNorm hc _) dd⟩,rfl⟩

theorem attained (p : F.Placed s A B C) (ha : 0<A) (hb : 0<B) (hc : 0<C) :
    IsLeast F.values (sInf F.values) := by
  obtain ⟨nx,ix⟩ := radical ha p.1
  obtain ⟨ny,iy⟩ := radical hb p.2.1
  obtain ⟨nz,iz⟩ := radical hc p.2.2
  have hi := F.integerLin ix iy iz 0 1 1 0
  have hg := (F.primitive_iff nx ny nz (0:ℤ) (1:ℤ) (1:ℤ) (0:ℤ)).mpr (by simp)
  obtain ⟨H,h⟩ : F.values.Nonempty := ⟨_,_,hi,hg,rfl⟩
  have fin := finite_below p ha hb hc H
  have ne := fin.toFinset_nonempty.mpr ⟨H,h,Set.mem_Iic.mpr le_rfl⟩
  let t := fin.toFinset.min' ne
  have ht : t ∈ F.values ∩ Set.Iic H := fin.mem_toFinset.mp (Finset.min'_mem _ ne)
  have mn : IsLeast F.values t := by
    refine ⟨ht.1,?_⟩
    intro u hu
    rcases le_total u H with l|l
    · exact Finset.min'_le _ u (fin.mem_toFinset.mpr ⟨hu,Set.mem_Iic.mpr l⟩)
    · exact (show t≤H from ht.2).trans l
  rw [mn.csInf_eq]
  exact mn

#print axioms finite_below
#print axioms attained
end BiFrame

/-- The value used by biBoundOfPPW is a minimum on the actual generator
heights of its field, for each of the four sign patterns. -/
theorem biAttained91 {κ : Type*} {P : κ → Prop} {D : κ → ℝ}
    {H : κ → Set ℝ} {s : Shape} (z : BiPPW P D H s) (l v : ℕ) (h : BiOK l v) :
    IsLeast (H ((biBoundOfPPW z).field (l,v))) (sInf (H ((biBoundOfPPW z).field (l,v)))) := by
  obtain ⟨ha,ab,bc,fa,fb,fc,rel,_⟩ := biRadSpec s h
  obtain ⟨K,kf,kc,F,p,e⟩ := (z.classify _ _ _ ha ab bc fa fb fc rel).2.2.2
  have a := Nat.zero_lt_one.trans ha
  change IsLeast (H (z.field (biA s l v) (biB s l v) (biC s l v)))
    (sInf (H (z.field (biA s l v) (biB s l v) (biC s l v))))
  rw [e]
  exact BiFrame.attained p a (a.trans ab) ((a.trans ab).trans bc)

#print axioms biAttained91
end K91
