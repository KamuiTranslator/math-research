import Scale90
open Finset
noncomputable section
namespace Box90
set_option maxHeartbeats 3800000
variable {κ : Type*}

def exp1 (t : ℝ) : ℝ := 1/12+t/2

lemma exponent_count {y t u : ℝ} (hy : 1≤y) (_ht : 1/6≤t) (ht' : t≤1/3)
    (ug : y^((6*t-1)/2) ≤ 32*u) :
    (constant*y^6)^(exp1 t) ≤ constant*32*u*y := by
  have c : 1≤constant := by norm_num [constant]
  have z : exp1 t ≤ 1 := by unfold exp1;linarith
  have a : constant^exp1 t ≤ constant :=
    (Real.rpow_le_rpow_of_exponent_le c z).trans (Real.rpow_one _).le
  have yp : 0<y := by linarith
  have e : (y^6)^exp1 t = y^((6*t-1)/2)*y := by
    rw [←Real.rpow_natCast_mul yp.le]
    rw [show (↑(6:ℕ):ℝ)*exp1 t=(6*t-1)/2+1 by unfold exp1;push_cast;ring]
    rw [Real.rpow_add yp, Real.rpow_one]
  rw [Real.mul_rpow (by linarith : 0≤constant) (by positivity),e]
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul a ug (by positivity) (by linarith)).trans
    (by rw [←mul_assoc])) yp.le

lemma take_width {y t : ℝ} (hy : 256≤y) (ht : 1/6≤t) (ht' : t≤1/3) :
    ∃ u : ℝ, 1≤u ∧ 256*u^2 ≤ y ∧ y^((6*t-1)/2)≤32*u ∧ u≤y^((6*t-1)/2) := by
  have yp : 1≤y := by linarith
  let w := y^((6*t-1)/2)
  have low : 1≤w := Real.one_le_rpow yp (by linarith)
  have hi : w^2≤y := by
    unfold w
    rw [←Real.rpow_mul_natCast (by linarith : 0≤y)]
    refine (Real.rpow_le_rpow_of_exponent_le yp ?_).trans (Real.rpow_one _).le
    push_cast;linarith
  by_cases a : w≤32
  · exact ⟨1,le_rfl,by linarith,by change w≤32*1;linarith,low⟩
  · exact ⟨w/32,by linarith,by nlinarith,by change w≤32*(w/32);linarith,by change w/32≤w;linarith⟩

theorem atScale {m : Model κ} (z : LatticeData m) {y t : ℝ} {k : ℕ}
    (us : 17280≤k) (large : ((960*2^k:ℕ):ℝ) ≤ y) (hy : 256≤y)
    (ht : 1/6≤t) (ht' : t≤1/3) :
    ∃ T : Finset κ, (constant*y^6)^(exp1 t) ≤ (constant*32*1152)*T.card ∧
      ∀ i∈T, target m (constant*y^6) t i := by
  classical
  obtain ⟨u,hu,hi,ug,uu⟩ := take_width hy ht ht'
  have a {x} (hx : valid u y x) : admiss x := by
    have b : (0:ℝ)<x.1 := by linarith [hx.1]
    have c : (0:ℝ)<x.2 := by linarith [hx.2.2.2.1]
    exact ⟨by exact_mod_cast b, hx.2.2.1, by exact_mod_cast c,
      hx.2.2.2.2.2.1,hx.2.2.2.2.2.2.1⟩
  obtain ⟨T,ct,qual⟩ := transfer exists_nat_gt us large (by linarith : 3≤y)
    hu hi m.fieldOf (fun x w hx hw h => z.same x w (a hx) (a hw) h)
    (target m (constant*y^6) t)
    (fun x hx sm => row z (by linarith) ht ht' hu ug uu hx sm)
  refine ⟨T,(exponent_count (by linarith : 1≤y) ht ht' ug).trans ?_,qual⟩
  unfold constant at *
  linarith only [ct]

theorem firstRow {m : Model κ} (z : LatticeData m) :
    ∃ Z₀ : ℝ, 0<Z₀ ∧ ∀ t : ℝ, 1/6≤t → t≤1/3 → ∀ Z : ℝ, Z₀≤Z →
      ∃ T : Finset κ, Z^(1/12+t/2) ≤ (constant*32*1152)*T.card ∧
      ∀ i∈T, target m Z t i := by
  have e : ∃ k : ℕ, 17280≤k := ⟨17280,le_rfl⟩
  obtain ⟨k,hk⟩ := e
  let Y₀ := max (256:ℝ) ((960*2^k:ℕ):ℝ)
  have hy : 256≤Y₀ := le_max_left _ _
  have hy' : ((960*2^k:ℕ):ℝ)≤Y₀ := le_max_right _ _
  have cp : 0<constant := by norm_num [constant]
  have hp : 0<Y₀ := by linarith
  refine ⟨constant*Y₀^6,by positivity,?_⟩
  intro t ht ht' Z large
  have zp : 0<Z := lt_of_lt_of_le (by positivity) large
  let y := (Z/constant)^((↑(6:ℕ):ℝ)⁻¹)
  have ylow : Y₀≤y := by
    apply (Real.le_rpow_inv_iff_of_pos hp.le (div_pos zp cp).le
      (by norm_num : (0:ℝ) < ↑(6:ℕ))).mpr
    rw [Real.rpow_natCast,le_div_iff₀ cp]
    rwa [mul_comm]
  have hz : constant*y^6=Z := by
    unfold y
    rw [Real.rpow_inv_natCast_pow (div_pos zp cp).le (by decide : 6≠0),mul_div_cancel₀ _ cp.ne']
  have res := atScale z hk (hy'.trans ylow) (hy.trans ylow) ht ht'
  rw [hz] at res
  exact res
#print axioms exponent_count
#print axioms take_width
#print axioms atScale
#print axioms firstRow
#check firstRow
end Box90
