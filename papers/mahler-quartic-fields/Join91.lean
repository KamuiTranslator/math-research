import Interface91
import PPW90
open Filter
noncomputable section
namespace K91
set_option maxHeartbeats 1400000
variable {κ : Type*} {P : κ → Prop} {D M : κ → ℝ} {A t e : ℝ}

private lemma cmp {x y : ℝ} (ha : 1 ≤ A) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (xp : 0 ≤ x) (yp : 0 ≤ y) (h : x ≤ A*y) : x^t ≤ A * y^t := by
  refine (Real.rpow_le_rpow xp h ht).trans ?_
  rw [Real.mul_rpow (by linarith) yp]
  exact mul_le_mul_of_nonneg_right
    ((Real.rpow_le_rpow_of_exponent_le ha ht').trans (Real.rpow_one _).le)
    (Real.rpow_nonneg yp t)

theorem scaleHit (ha : 1 ≤ A) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h : Scale P D M t e A) : Hit P D M t e (A^2) := by
  obtain ⟨w,hw⟩ := eventually_atTop.1 h
  have ap : 0 < A := by linarith
  refine ⟨(A^e*A)⁻¹,by positivity,eventually_atTop.2 ⟨max 1 (w*A),?_⟩⟩
  intro Z hZ
  have zp : 0 < Z := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hZ)
  let W := Z/A
  have wp : 0 < W := div_pos zp ap
  have ze : A*W=Z := mul_div_cancel₀ _ ap.ne'
  obtain ⟨S,hs,hx⟩ := hw W ((le_div_iff₀ ap).mpr ((le_max_right _ _).trans hZ))
  refine ⟨S,?_,?_⟩
  · rw [←ze,Real.mul_rpow ap.le wp.le,inv_mul_le_iff₀ (by positivity),mul_assoc]
    exact mul_le_mul_of_nonneg_left hs (by positivity)
  intro x hmem
  obtain ⟨p,dl,dh,ml,mh⟩ := hx x hmem
  have dp := pos_of_mul_pos_right (wp.trans_le dl) ap.le
  refine ⟨p,dh.trans ze.le,?_,?_⟩
  · have b := (cmp ha ht ht' dp.le wp.le dh).trans (mul_le_mul_of_nonneg_left ml ap.le)
    rwa [sq,mul_assoc]
  · have b := mh.trans (mul_le_mul_of_nonneg_left (cmp ha ht ht' wp.le dp.le dl) ap.le)
    rwa [sq,mul_assoc]

theorem hit_mono {C : ℝ} (hd : ∀ i, 0 ≤ D i) (ha : 0 < A) (hc : A ≤ C) (h : Hit P D M t e A) :
    Hit P D M t e C := by
  obtain ⟨c,hc1,hc2⟩ := h
  refine ⟨c,hc1,?_⟩
  filter_upwards [hc2] with Z hz
  obtain ⟨S,sz,sel⟩ := hz
  refine ⟨S,sz,?_⟩
  intro i hi
  obtain ⟨pi,d,dm,md⟩ := sel i hi
  have dt := Real.rpow_nonneg (hd i) t
  have mi : 0 ≤ M i := nonneg_of_mul_nonneg_right (dt.trans dm) ha
  exact ⟨pi,d,dm.trans (mul_le_mul_of_nonneg_right hc mi),md.trans (mul_le_mul_of_nonneg_right hc dt)⟩

def firstA : ℝ := Box90.constant*1024*576

theorem firstHit {m : Box90.Model κ} (z : Box90.PPWInput m)
    {t : ℝ} (tl : 1/6 ≤ t) (th : t ≤ 1/3) :
    Hit m.typeOK m.disc (fun i => sInf (m.heights i)) t (1/12+t/2) firstA := by
  obtain ⟨Z0,_,h⟩ := Box90.firstRowPPW z
  have cp : 0 < Box90.constant*32*1152 := by norm_num [Box90.constant]
  refine ⟨_,inv_pos.mpr cp,eventually_atTop.2 ⟨Z0,?_⟩⟩
  intro Z hz
  obtain ⟨S,ns,sel⟩ := h t tl th Z hz
  refine ⟨S,(inv_mul_le_iff₀ cp).mpr ns,?_⟩
  intro i hi
  obtain ⟨p,d,dm,md⟩ := sel i hi
  have dd : 0 ≤ m.disc i ^ t := by
    by_contra! hneg
    have lt : 36*3*4*256 < (firstA:ℝ) := by norm_num [firstA,Box90.constant]
    unfold firstA Box90.constant at *
    linarith
  exact ⟨p,d,dm,md.trans (mul_le_mul_of_nonneg_right (by norm_num [firstA,Box90.constant]) dd)⟩

def Row (P : κ → Prop) (D M : κ → ℝ) (l u : ℝ) (e : ℝ → ℝ) (A : ℝ) : Prop :=
  ∀ t : ℝ, l ≤ t → t ≤ u → Hit P D M t (e t) A

theorem merge_rows {P₁ P₂ P₃ P₄ : κ → Prop} (hd : ∀ i, 0 ≤ D i)
    {A₁ A₂ A₃ A₄ A₅ A₆ A₇ : ℝ}
    (a1 : 0<A₁) (a2 : 0<A₂) (a3 : 0<A₃) (a4 : 0<A₄) (a5 : 0<A₅) (a6 : 0<A₆) (a7 : 0<A₇)
    (r1 : Row P₁ D M (1/6) (1/3) (fun t => 1/12+t/2) A₁)
    (r2 : Row P₁ D M (1/3) (1/2) (fun t => (6*t-1)/4) A₂)
    (r3 : Row P₂ D M (1/3) 1 (fun t => t/2) A₃)
    (r4 : Row P₃ D M (1/6) (1/4) (fun t => (1-2*t)/4) A₄)
    (r5 : Row P₃ D M (1/4) (1/2) (fun _ => 1/4) A₅)
    (r6 : Row P₄ D M (1/4) (1/2) (fun _ => 1/4) A₆)
    (r7 : Row P₄ D M (1/2) 1 (fun _ => 1/4) A₇) :
    ∃ C : ℝ, 0 < C ∧
    Row P₁ D M (1/6) (1/3) (fun t => 1/12+t/2) C ∧
    Row P₁ D M (1/3) (1/2) (fun t => (6*t-1)/4) C ∧
    Row P₂ D M (1/3) 1 (fun t => t/2) C ∧
    Row P₃ D M (1/6) (1/4) (fun t => (1-2*t)/4) C ∧
    Row P₃ D M (1/4) (1/2) (fun _ => 1/4) C ∧
    Row P₄ D M (1/4) 1 (fun _ => 1/4) C := by
  refine ⟨A₁+A₂+A₃+A₄+A₅+A₆+A₇,by positivity,?_,?_,?_,?_,?_,?_⟩
  · exact fun t l u => hit_mono hd a1 (by linarith) (r1 t l u)
  · exact fun t l u => hit_mono hd a2 (by linarith) (r2 t l u)
  · exact fun t l u => hit_mono hd a3 (by linarith) (r3 t l u)
  · exact fun t l u => hit_mono hd a4 (by linarith) (r4 t l u)
  · exact fun t l u => hit_mono hd a5 (by linarith) (r5 t l u)
  · intro t l u
    rcases le_total t (1/2) with g|g
    · exact hit_mono hd a6 (by linarith) (r6 t l g)
    · exact hit_mono hd a7 (by linarith) (r7 t g u)
#print axioms scaleHit
#print axioms firstHit
#print axioms merge_rows
end K91
