import ImagScale91Sum

/-! Mahler R3 §5, S91 R1. Conditional on the field interface,
the entire imaginary cyclic row has one absolute scale constant. -/
open Finset Filter
namespace K91
noncomputable section
set_option maxHeartbeats 1500000
variable {κ : Type*} {P : κ → Prop} {D M : κ → ℝ}

private theorem imagFit91 (h : CyBound P D M true) {W t Y H : ℝ} {b q : ℕ}
    (Y1 : 1 ≤ Y) (H1 : 1 ≤ H) (WD : W = H^2 * (Y^2)^3) (WM : W^t = H^2 * Y^2)
    (b1 : 1 ≤ b) (okb : OKB b) (okq : OKq b q)
    (bl : Y ≤ 2*(b:ℝ)) (bu : (b:ℝ) ≤ 2*Y)
    (ql : H ≤ (q:ℝ)) (qu : (q:ℝ) ≤ 2*H) :
    Fit P D M 128000 W t (h.field (b,q)) := by
  have y0 : 0 ≤ Y := zero_le_one.trans Y1
  have h0 : 0 ≤ H := zero_le_one.trans H1
  have dlow : Y^2 ≤ 4*((b:ℝ)^2+1) := by
    linarith only [pow_le_pow_left₀ y0 bl 2]
  have dhigh : (b:ℝ)^2+1 ≤ 5*Y^2 := by
    linarith only [pow_le_pow_left₀ (Nat.cast_nonneg b) bu 2, one_le_pow₀ Y1 (n:=2)]
  have qlow := pow_le_pow_left₀ h0 ql 2
  have qhigh := pow_le_pow_left₀ (Nat.cast_nonneg q) qu 2
  have ld := mul_le_mul qlow (pow_le_pow_left₀ (sq_nonneg Y) dlow 3)
    (by positivity) (by positivity)
  have ud := mul_le_mul qhigh (pow_le_pow_left₀ (by positivity) dhigh 3)
    (by positivity) (by positivity)
  have lm := mul_le_mul qlow dlow (by positivity) (by positivity)
  have um := mul_le_mul qhigh dhigh (by positivity) (by positivity)
  obtain ⟨dd,du⟩ := h.disc b q b1 okb okq
  obtain ⟨md,mu⟩ := h.imagH rfl b q b1 okb okq
  refine ⟨h.kind b q b1 okb okq,?_,?_,?_,?_⟩
  · linarith only [WD,ld,dd,show 0 ≤ H^2*(Y^2)^3 by positivity]
  · linarith only [WD,ud,du]
  · linarith only [WM,lm,md,show 0 ≤ H^2*Y^2 by positivity]
  · linarith only [WM,um,mu,show 0 ≤ H^2*Y^2 by positivity]

private theorem imagPowers91 {W t u v : ℝ} (w : 0 < W)
    (eu : u = (1-t)/4) (ev : v = (3*t-1)/4) :
    W = (W^v)^2 * ((W^u)^2)^3 ∧ W^t = (W^v)^2 * (W^u)^2 ∧
    W^(t/2) = W^u * W^v := by
  have q : (W^v)^2 = W^(v*2) := by
    simpa only [Nat.cast_ofNat] using (Real.rpow_mul_natCast w.le v 2).symm
  have b : (W^u)^2 = W^(u*2) := by
    simpa only [Nat.cast_ofNat] using (Real.rpow_mul_natCast w.le u 2).symm
  have b3 : (W^(u*2))^3 = W^(u*2*3) := by
    simpa only [Nat.cast_ofNat] using (Real.rpow_mul_natCast w.le (u*2) 3).symm
  rw [q,b,b3,←Real.rpow_add w,←Real.rpow_add w,←Real.rpow_add w]
  rw [show v*2+u*2*3 = 1 by linarith, Real.rpow_one, show v*2+u*2 = t by linarith,
    show u+v = t/2 by linarith]
  exact ⟨rfl,rfl,rfl⟩

theorem imagScale (h : CyBound P D M true) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ t : ℝ, 1/3 ≤ t → t ≤ 1 → Scale P D M t (t/2) A := by
  refine ⟨128000, by norm_num, ?_⟩
  intro t lo hi
  let u := (1-t)/4
  let v := (3*t-1)/4
  have hu : 0 ≤ u := by unfold u;linarith
  have hv : 0 ≤ v := by unfold v;linarith
  unfold Scale
  filter_upwards [scaleB91 hu, scaleQ91 hu hv, eventually_ge_atTop (1:ℝ)]
    with W Bs Qs w
  have Y1 := Real.one_le_rpow w hu
  have H1 := Real.one_le_rpow w hv
  obtain ⟨S,card,mem⟩ := Bs
  obtain ⟨WD,WM,WE⟩ := imagPowers91 (u:=u) (v:=v) (t:=t) (zero_lt_one.trans_le w) rfl rfl
  refine cySigma91 (C:=100) h card (fun b hb => ⟨(mem b hb).1,(mem b hb).2.1⟩)
    (by norm_num) (zero_le_one.trans H1) WE.le ?_
  intro b hb
  obtain ⟨b1,okb,bl,bu⟩ := mem b hb
  obtain ⟨Q,num,qa⟩ := Qs b okb bu
  refine ⟨Q,num,?_⟩
  intro q hq
  obtain ⟨okq,ql,qu⟩ := qa q hq
  exact ⟨okq,imagFit91 h Y1 H1 WD WM b1 okb okq bl bu ql qu⟩

#print axioms imagFit91
#print axioms imagPowers91
#print axioms imagScale
end
end K91
