import HS92
open Matrix Complex Finset Filter Topology
open scoped ComplexConjugate Matrix.Norms.Frobenius
noncomputable section
namespace SC92
variable {A : Type} [Fintype A] [DecidableEq A]
set_option maxHeartbeats 1800000

namespace CurveProof

omit [Fintype A] [DecidableEq A] in
private lemma swapSym (i j : A × A) : i = j.swap ↔ j = i.swap :=
  ⟨fun h => by rw [h, Prod.swap_swap], fun h => by rw [h, Prod.swap_swap]⟩

omit [Fintype A] in
private lemma swapHerm : (F A)ᴴ = F A := by
  ext i j
  simp only [conjTranspose_apply, F, Matrix.of_apply, swapSym j i]
  split <;> simp

private lemma swapSquare : F A * F A = 1 := by
  ext i j
  simp [Matrix.mul_apply, F, Matrix.one_apply]

private lemma swapBoth (T : Op A) : F A * T * F A = SC89.flipW T := by
  have left (i j : A × A) : (F A * T) i j = T i.swap j := by
    simp only [Matrix.mul_apply, F, Matrix.of_apply, swapSym i, ite_mul, one_mul, zero_mul,
      Fintype.sum_ite_eq']
  ext i j
  rw [Matrix.mul_apply]
  simp only [left]
  simp only [F, Matrix.of_apply, mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq',
    SC89.flipW]

private lemma baseProj : proj (p0 A) := by
  have trF : (F A).trace = Fintype.card A := by
    simp only [trace, diag_apply, Fintype.sum_prod_type, F, Matrix.of_apply, Prod.swap_prod_mk,
      Prod.mk.injEq]
    simp [show ∀ i j : A, (i = j ∧ j = i) ↔ j = i from fun i j => ⟨And.right, fun h => ⟨h.symm,h⟩⟩]
  refine ⟨?_, ?_, ?_⟩
  · change (p0 A)ᴴ = p0 A
    simp [p0, swapHerm]
  · have sq : ((1 : Op A) - F A) * (1 - F A) = (2:ℂ) • ((1 : Op A) - F A) := by
      rw [sub_mul, one_mul, mul_sub, mul_one, swapSquare, two_smul]
      abel
    rw [p0, smul_mul_assoc, mul_smul_comm, sq,
      inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
  · rw [p0, trace_smul, smul_eq_mul, trace_sub, trF, trace_one, Fintype.card_prod,
      Nat.cast_mul]
    ring

/-- The skew-adjoint generator K = F T has commutator [K,p₀] = T. -/
private lemma generator {T : Op A} (n : normal T) :
    ∃ K : Op A, Kᴴ = -K ∧ K * p0 A - p0 A * K = T := by
  have f : F A * T * F A = -T := (swapBoth T).trans n.2.1
  have g : F A * (F A * T) = T := by rw [← mul_assoc, swapSquare, one_mul]
  have h : T * F A = -(F A * T) := by
    calc
      _ = F A * (F A * T * F A) := by rw [← mul_assoc (F A), g]
      _ = _ := by rw [f, mul_neg]
  refine ⟨F A * T, by rw [conjTranspose_mul, n.1.eq, swapHerm, h], ?_⟩
  rw [p0, mul_smul_comm, smul_mul_assoc, ← smul_sub, mul_sub, sub_mul, mul_one,
    one_mul, f, g]
  have e : F A * T - -T - (F A * T - T) = (2:ℂ) • T := by rw [two_smul]; abel
  rw [e, inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

private lemma conjugateProj {U Q : Op A} (hu : Uᴴ * U = 1) (hq : proj Q) :
    proj (U * Q * Uᴴ) := by
  refine ⟨?_, ?_, ?_⟩
  · change (U * Q * Uᴴ)ᴴ = _
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hq.1.eq, mul_assoc]
  · rw [← mul_assoc, ← mul_assoc, mul_assoc (U*Q) Uᴴ U, hu, mul_one,
      mul_assoc U Q Q, hq.2.1]
  · rw [trace_mul_cycle, hu, one_mul]
    exact hq.2.2

/-- The numerator and denominator of the Cayley transform commute and are
adjoints. In particular the transform is unitary. -/
private lemma cayley {M N : Op A} (mn : M * N = N * M) (h : Mᴴ = N)
    (hm : IsUnit M.det) (hn : IsUnit N.det) :
    ∃ U : Op A, Uᴴ * U = 1 ∧ M * U = N ∧ Uᴴ * N = M := by
  let U := M⁻¹ * N
  have h' : Nᴴ = M := by rw [← h, conjTranspose_conjTranspose]
  have u : U * Uᴴ = 1 := by
    unfold U
    rw [conjTranspose_mul, conjTranspose_nonsing_inv, h, h', ← mul_assoc,
      mul_assoc M⁻¹ N M, ← mn, ← mul_assoc M⁻¹ M, nonsing_inv_mul M hm, one_mul,
      mul_nonsing_inv N hn]
  refine ⟨U, mul_eq_one_comm.mp u, ?_, ?_⟩
  · unfold U; rw [← mul_assoc, mul_nonsing_inv M hm, one_mul]
  · unfold U
    rw [conjTranspose_mul, conjTranspose_nonsing_inv, h, h', mul_assoc,
      nonsing_inv_mul N hn, mul_one]

/-- Exact secant formula, before taking the limit at zero. -/
private lemma secant {K T : Op A} (hk : Kᴴ = -K) (kt : K * p0 A - p0 A * K = T)
    (t : ℝ) (X M N : Op A) (x : X = ((t:ℂ)/2) • K) (m : M = 1 - X) (n : N = 1 + X)
    (hm : IsUnit M.det) (hn : IsUnit N.det) :
    ∃ P : Op A, proj P ∧ P - p0 A = (t:ℂ) • (M⁻¹ * T * N⁻¹) := by
  have mn : M * N = N * M := by
    rw [m, n, sub_mul, one_mul, mul_add, mul_one, add_mul, one_mul, mul_sub, mul_one]
    abel
  have adj : Mᴴ = N := by
    rw [m, n, x, conjTranspose_sub, conjTranspose_one, conjTranspose_smul, hk]
    simp
  obtain ⟨U, hu, mu, un⟩ := cayley mn adj hm hn
  let P := U * p0 A * Uᴴ
  have prod : M * P * N = N * p0 A * M := by
    unfold P
    rw [← mul_assoc M, ← mul_assoc M, mu, mul_assoc (N * p0 A), un]
  have tan : X * p0 A - p0 A * X + (X * p0 A - p0 A * X) = (t:ℂ) • T := by
    rw [x, smul_mul_assoc, mul_smul_comm, ← smul_sub, kt, ← add_smul,
      show (t:ℂ)/2 + (t:ℂ)/2 = (t:ℂ) by ring]
  have e : M * (P - p0 A) * N = (t:ℂ) • T := by
    rw [mul_sub, sub_mul, prod, m, n, ← tan]
    simp only [mul_sub, sub_mul, mul_add, add_mul, one_mul, mul_one]
    abel
  refine ⟨P, conjugateProj hu baseProj, ?_⟩
  calc
    _ = M⁻¹ * (M * (P - p0 A) * N) * N⁻¹ := by
      rw [← mul_assoc M⁻¹, ← mul_assoc M⁻¹, nonsing_inv_mul M hm, one_mul,
        mul_assoc, mul_nonsing_inv N hn, mul_one]
    _ = _ := by rw [e, mul_smul_comm, smul_mul_assoc]

private lemma invContinuous (M : ℝ → Op A) (c : Continuous M) (h : M 0 = 1) :
    ContinuousAt (fun t => (M t)⁻¹) 0 := by
  have z : (M 0).det ≠ 0 := by rw [h, det_one]; exact one_ne_zero
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact (c.matrix_det.continuousAt.inv₀ z).smul c.matrix_adjugate.continuousAt

private lemma smallTime (M N : ℝ → Op A) (T : Op A) (cm : Continuous M)
    (cn : Continuous N) (m : M 0 = 1) (n : N 0 = 1) (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) :
    ∃ t : ℝ, 0 < t ∧ t < a ∧ IsUnit (M t).det ∧ IsUnit (N t).det ∧
      hs ((M t)⁻¹ * T * (N t)⁻¹ - T) < b := by
  let E := fun t => (M t)⁻¹ * T * (N t)⁻¹ - T
  have ce : ContinuousAt E 0 :=
    (((invContinuous M cm m).mul continuousAt_const).mul (invContinuous N cn n)).sub
      continuousAt_const
  have e0 : ‖E 0‖ < b := by
    have oi : (1 : Op A)⁻¹ = 1 := Matrix.inv_eq_left_inv (one_mul _)
    simp only [E, m, n, oi, one_mul, mul_one, sub_self, norm_zero]
    exact hb
  have ev : ∀ᶠ t in 𝓝 (0:ℝ), t < a ∧ IsUnit (M t).det ∧ IsUnit (N t).det ∧ hs (E t) < b := by
    have evM := cm.matrix_det.continuousAt.eventually_ne
      (show (M 0).det ≠ 0 by rw [m, det_one]; exact one_ne_zero)
    have evN := cn.matrix_det.continuousAt.eventually_ne
      (show (N 0).det ≠ 0 by rw [n, det_one]; exact one_ne_zero)
    have evB : ∀ᶠ t in 𝓝 (0:ℝ), ‖E t‖ < b :=
      ce.norm.eventually_lt continuousAt_const e0
    have evA : ∀ᶠ t in 𝓝 (0:ℝ), t < a := Iio_mem_nhds ha
    filter_upwards [evA, evM, evN, evB] with t ht hm hn he
    exact ⟨ht, isUnit_iff_ne_zero.mpr hm, isUnit_iff_ne_zero.mpr hn,
      by rw [hs_frob]; exact he⟩
  have pos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  exact (pos.and (ev.filter_mono nhdsWithin_le_nhds)).exists

end CurveProof

open CurveProof

/-- Every normal tangent direction is realized to arbitrary relative error by
a projection of the prescribed trace at an arbitrarily small positive time. -/
theorem curve {T : Op A} (n : normal T) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∃ t : ℝ, 0 < t ∧ t < a ∧ ∃ P : Op A, proj P ∧
      hs ((P - p0 A) - (t:ℂ) • T) ≤ b*t := by
  obtain ⟨K, hk, kt⟩ := generator n
  let X := fun t : ℝ => ((t:ℂ)/2) • K
  let M := fun t : ℝ => (1 : Op A) - X t
  let N := fun t : ℝ => (1 : Op A) + X t
  have cx : Continuous X := (Complex.continuous_ofReal.div_const 2).smul continuous_const
  have cm : Continuous M := continuous_const.sub cx
  have cn : Continuous N := continuous_const.add cx
  obtain ⟨t, ht, ta, hm, hn, he⟩ := smallTime M N T cm cn (by simp [M, X])
    (by simp [N, X]) a b ha hb
  obtain ⟨P, hp, ep⟩ := secant hk kt t (X t) (M t) (N t) rfl rfl rfl hm hn
  refine ⟨t, ht, ta, P, hp, ?_⟩
  rw [ep, ← smul_sub, hs_smul, Complex.norm_of_nonneg ht.le, mul_comm b]
  exact mul_le_mul_of_nonneg_left he.le ht.le

#print axioms curve
end SC92
end
