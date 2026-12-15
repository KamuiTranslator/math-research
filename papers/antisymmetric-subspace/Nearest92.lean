import SLib92

open Matrix Complex Finset
open scoped MatrixOrder ComplexOrder ComplexConjugate Kronecker
noncomputable section
namespace SC92
set_option maxHeartbeats 2000000
variable {A : Type} [Fintype A] [DecidableEq A]

omit [Fintype A] in
private lemma nFsym (i j : A × A) : F A i j = F A j i := by
  have he : i = j.swap ↔ j = i.swap := by
    constructor <;> intro h <;> simp [h]
  simp [F, he]

omit [Fintype A] in
private lemma nFherm : (F A).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  rw [nFsym j i]
  simp [F, apply_ite]

private lemma nFright (D : Op A) (i j : A × A) : (D * F A) i j = D i j.swap := by
  simp [Matrix.mul_apply, F]

private lemma nFleft (D : Op A) (i j : A × A) : (F A * D) i j = D i.swap j := by
  simp only [Matrix.mul_apply]
  simp_rw [nFsym i]
  simp [F]

private lemma nFsq : F A * F A = 1 := by
  ext i j
  rw [nFright]
  simp [F, Matrix.one_apply]

omit [Fintype A] [DecidableEq A] in
private lemma nSwapHerm (U : Matrix A A ℂ) : (swapU U).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp [swapU, mul_comm]

private lemma nSwapSq {U : Matrix A A ℂ} (hu : unit U) : swapU U * swapU U = 1 := by
  ext ⟨a,b⟩ ⟨c,d⟩
  calc
    _ = (U * Uᴴ) b d * (Uᴴ * U) a c := by
      simp only [Matrix.mul_apply, swapU, Matrix.of_apply, Fintype.sum_prod_type,
        Matrix.conjTranspose_apply, Complex.star_def, Finset.sum_mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = _ := by by_cases e : a = c <;> simp [hu.1, hu.2, Matrix.one_apply, e]

omit [DecidableEq A] in
private lemma nHSsq {M : Op A} (h : M.IsHermitian) : hs M ^ 2 = (M*M).trace.re := by
  have hn : 0 ≤ hs2 M := sum_nonneg fun _ _ => sum_nonneg fun _ _ => normSq_nonneg _
  rw [hs, Real.sq_sqrt hn]
  simp only [hs2, trace, diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have hij : conj (M i j) = M j i := h.apply j i
  rw [← hij, Complex.mul_conj, Complex.ofReal_re]

private lemma nExpansion {D J : Op A} (hd : D.IsHermitian) (hj : J.IsHermitian)
    (sq : J*J=1) :
    hs (D + (2:ℂ)⁻¹ • J) ^ 2 =
      ((D*D).trace + (D*J).trace + (2:ℂ)⁻¹ * (2:ℂ)⁻¹ * (1 : Op A).trace).re := by
  have he : (D + (2:ℂ)⁻¹ • J).IsHermitian := by
    change (D + (2:ℂ)⁻¹ • J)ᴴ = _
    simp [hd.eq, hj.eq]
  rw [nHSsq he]
  apply congrArg Complex.re
  simp only [add_mul, mul_add, mul_smul_comm, smul_mul_assoc, sq, trace_add, trace_smul,
    smul_eq_mul, trace_mul_comm J D]
  ring

private lemma nMinimum {P D : Op A} (n : near P) (hd : D.IsHermitian)
    (de : D = P - (2:ℂ)⁻¹ • (1 : Op A)) {U : Matrix A A ℂ} (hu : unit U) :
    (D * F A).trace.re ≤ (D * swapU U).trace.re := by
  have h := pow_le_pow_left₀ (show 0 ≤ hs (P - p0 A) from Real.sqrt_nonneg _) (n U hu) 2
  rw [p0, orbit] at h
  have rest (J : Op A) : P - (2:ℂ)⁻¹ • ((1 : Op A) - J) = D + (2:ℂ)⁻¹ • J := by
    rw [de, smul_sub]; abel
  rw [rest, rest, nExpansion hd nFherm nFsq, nExpansion hd (nSwapHerm U) (nSwapSq hu)] at h
  simp only [Complex.add_re] at h
  linarith

private lemma nRotate {X : Matrix A A ℂ} {a : ℝ} (hx : X.IsHermitian)
    (xx : X*X = (a:ℂ) • X) {c : ℂ} (hc : c + conj c + c * conj c * (a:ℂ) = 0) :
    unit (1 + c • X) := by
  have aux (b d : ℂ) (hh : b + d + b*d*(a:ℂ) = 0) :
      ((1:Matrix A A ℂ) + b • X) * (1 + d • X) = 1 := by
    simp only [add_mul, mul_add, one_mul, mul_one, mul_smul_comm, smul_mul_assoc, xx,
      smul_smul]
    have z : b • X + d • X + (b * d * (a:ℂ)) • X = 0 := by
      rw [← add_smul, ← add_smul, hh, zero_smul]
    rw [smul_add d, smul_smul d, show d * (b * (a:ℂ)) = b * d * (a:ℂ) by ring]
    calc
      _ = 1 + (b • X + d • X + (b * d * (a:ℂ)) • X) := by abel
      _ = _ := by rw [z, add_zero]
  unfold unit
  simp only [conjTranspose_add, conjTranspose_one, conjTranspose_smul, hx.eq, Complex.star_def]
  exact ⟨aux _ _ (by rw [add_comm (conj c) c, mul_comm (conj c) c, hc]), aux _ _ hc⟩

private def nJ (X : Matrix A A ℂ) : Op A := (1 : Matrix A A ℂ) ⊗ₖ X
private def nQ (X : Matrix A A ℂ) : Op A :=
  Matrix.of fun i j => X i.2 j.1 * conj (X j.2 i.1)

private lemma nSwapFormula {X : Matrix A A ℂ} (hx : X.IsHermitian) (c : ℂ) :
    swapU (1 + c • X) = F A + c • (nJ X * F A) + conj c • (F A * nJ X) +
      (c * conj c) • nQ X := by
  ext ⟨i,j⟩ ⟨k,l⟩
  have hij : conj (X l i) = X i l := hx.apply i l
  simp only [swapU, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    map_add, map_mul, hij, nFright, nFleft, nJ, nQ, kronecker_apply, Prod.swap_prod_mk]
  have hf : F A (i,j) (k,l) = (1 : Matrix A A ℂ) j k * (1 : Matrix A A ℂ) i l := by
    by_cases e : i = l <;> simp [F, Matrix.one_apply, e]
  rw [hf]
  have hli : conj ((1 : Matrix A A ℂ) l i) = (1 : Matrix A A ℂ) i l := by
    simp [Matrix.one_apply, apply_ite, eq_comm]
  rw [hli]
  ring

private lemma nConjTrace {D : Op A} (hd : D.IsHermitian) {X : Matrix A A ℂ}
    (hx : X.IsHermitian) :
    (D * (nJ X * F A)).trace = conj (D * (F A * nJ X)).trace := by
  have jh : (nJ X)ᴴ = nJ X := by
    ext i j
    change conj ((1 : Matrix A A ℂ) j.1 i.1 * X j.2 i.2) =
      (1 : Matrix A A ℂ) i.1 j.1 * X i.2 j.2
    have he : conj (X j.2 i.2) = X i.2 j.2 := hx.apply i.2 j.2
    rw [map_mul, he]
    by_cases e : i.1 = j.1
    · simp [Matrix.one_apply, e]
    · simp [Matrix.one_apply, e, Ne.symm e]
  rw [← Complex.star_def, ← trace_conjTranspose, conjTranspose_mul, conjTranspose_mul,
    jh, nFherm.eq, hd.eq, trace_mul_comm]

private lemma nVariation {D : Op A} (hd : D.IsHermitian) {X : Matrix A A ℂ}
    (hx : X.IsHermitian) {c : ℂ}
    (h : (D * F A).trace.re ≤ (D * swapU (1 + c • X)).trace.re) :
    let z := (SC89.part (SC89.flipW (D * F A)) * X).trace
    let w := (D * nQ X).trace
    0 ≤ (c * conj z + conj c * z + c * conj c * w).re := by
  have ej : (D * (F A * nJ X)).trace = (SC89.part (SC89.flipW (D * F A)) * X).trace := by
    rw [← Matrix.mul_assoc, nJ, SC89.part_prod]
  rw [nSwapFormula hx] at h
  simp only [mul_add, mul_smul_comm, trace_add, trace_smul, smul_eq_mul, nConjTrace hd hx,
    ej, Complex.add_re] at h
  dsimp only
  simp only [Complex.add_re]
  linarith

/-- A rational parametrization of the phase circle makes optimality affine in t. -/
private lemma nStationary (a : ℝ) (ha : a ≠ 0) (z w : ℂ)
    (h : ∀ c : ℂ, c + conj c + c * conj c * (a:ℂ) = 0 →
      0 ≤ (c * conj z + conj c * z + c * conj c * w).re) : z.im = 0 := by
  have allT (t : ℝ) : 0 ≤ w.re - a*z.re - t*z.im := by
    let q := (a^2+t^2)⁻¹
    have hpos : 0 < a^2+t^2 := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg t)
    have qp : 0 < q := inv_pos.mpr hpos
    have dq : (a^2+t^2)*q = 1 := mul_inv_cancel₀ hpos.ne'
    let c : ℂ := ⟨-2*a*q,-2*t*q⟩
    have cc : c * conj c = (↑(4*q) : ℂ) := by
      apply Complex.ext
      · change (-2*a*q)*(-2*a*q) - (-2*t*q)*(-(-2*t*q)) = 4*q
        linear_combination 4*q*dq
      · change (-2*a*q)*(-(-2*t*q)) + (-2*t*q)*(-2*a*q) = 0
        ring
    have c0 : c + conj c + c * conj c * (a:ℂ) = 0 := by
      rw [cc]
      apply Complex.ext <;> simp [c, mul_re, mul_im]
      ring
    have hq := h c c0
    rw [cc] at hq
    simp [c, mul_re, mul_im] at hq
    apply (mul_nonneg_iff_of_pos_left (show 0 < 4*q by linarith)).mp
    linarith
  by_contra hn
  have bad := allT ((w.re - a*z.re + 1)/z.im)
  rw [div_mul_cancel₀ _ hn] at bad
  linarith

omit [DecidableEq A] in
private lemma nPolarize (M : Matrix A A ℂ) (h : ∀ v : A → ℂ, (star v ⬝ᵥ M *ᵥ v).im = 0)
    (x y : A → ℂ) : conj (star y ⬝ᵥ M *ᵥ x) = star x ⬝ᵥ M *ᵥ y := by
  have hs := h (x + y)
  have hi := h (x + I • y)
  simp only [star_add, star_smul, Complex.star_def, Complex.conj_I, mulVec_add,
    mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, add_im, add_re, mul_im, mul_re, neg_re, neg_im, I_re, I_im, h] at hs hi
  apply Complex.ext <;> simp only [conj_re, conj_im] <;> linarith [h x, h y]

private lemma nForce {D : Op A} (hd : D.IsHermitian)
    (h : ∀ U : Matrix A A ℂ, unit U → (D * F A).trace.re ≤ (D * swapU U).trace.re) :
    (SC89.part (SC89.flipW (D * F A))).IsHermitian := by
  let M := SC89.part (SC89.flipW (D * F A))
  have hv (v : A → ℂ) : (star v ⬝ᵥ M *ᵥ v).im = 0 := by
    by_cases vz : v = 0
    · simp [vz]
    let X := vecMulVec v (star v)
    have hx : X.IsHermitian := (posSemidef_vecMulVec_self_star v).isHermitian
    let a := (star v ⬝ᵥ v).re
    have ea : (a:ℂ) = star v ⬝ᵥ v := by
      apply Complex.ext
      · rfl
      · have hp : 0 ≤ star v ⬝ᵥ v := dotProduct_star_self_nonneg _
        exact hp.2
    have ha : a ≠ 0 := by
      intro z
      exact vz (dotProduct_star_self_eq_zero.mp (by rw [← ea, z, ofReal_zero]))
    have xx : X * X = (a:ℂ) • X := by
      unfold X
      rw [ea, vecMulVec_mul_vecMulVec]
      ext i j
      simp [vecMulVec_apply]
      ring
    have ev : star v ⬝ᵥ M *ᵥ v = (M*X).trace := by
      rw [show X = vecMulVec v (star v) from rfl, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
    rw [ev]
    apply nStationary a ha _ (D * nQ X).trace
    intro c hc
    exact nVariation hd hx (h _ (nRotate hx xx hc))
  apply Matrix.IsHermitian.ext
  intro i j
  have e := nPolarize M hv (Pi.single i 1) (Pi.single j 1)
  simpa [Complex.star_def, M, dotProduct, Pi.single_apply, mulVec, apply_ite] using e

private lemma nNormal {D : Op A} (hd : D.IsHermitian)
    (hm : (SC89.part (SC89.flipW (D * F A))).IsHermitian) : normal (off D) := by
  have fh : (SC89.flipW D).IsHermitian := Matrix.IsHermitian.ext fun i j => hd.apply i.swap j.swap
  refine ⟨?_, ?_, ?_⟩
  · change (off D)ᴴ = _
    simp [off, hd.eq, fh.eq]
  · ext i j
    simp [off, SC89.flipW]
    ring
  · ext i j
    have e : conj (∑ k, D (k,j) (i,k)) = ∑ k, D (k,i) (j,k) := by
      simpa only [Complex.star_def, SC89.part, SC89.flipW, Matrix.of_apply, Prod.swap_prod_mk,
        nFright] using hm.apply i j
    simp only [map_sum, show ∀ i j, conj (D i j) = D j i from fun i j => hd.apply j i] at e
    simp only [SC89.part, SC89.flipW, Matrix.of_apply, Prod.swap_prod_mk, nFright, off,
      Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, ← mul_sum, sum_sub_distrib, e,
      sub_self, mul_zero, Matrix.zero_apply]

theorem nearest_normal {P : Op A} (hp : proj P) (n : near P) : normal (off (P - p0 A)) := by
  let D := P - (2:ℂ)⁻¹ • (1 : Op A)
  have hd : D.IsHermitian := by
    change Dᴴ = D
    simp [D, hp.1.eq]
  have eq : off (P - p0 A) = off D := by
    have he : P - p0 A = D + (2:ℂ)⁻¹ • F A := by
      rw [p0, smul_sub]; unfold D; abel
    have hf (i j : A × A) : F A i.swap j.swap = F A i j := by
      rw [nFsym i j]
      simp [F, eq_comm]
    rw [he]
    ext i j
    simp only [off, SC89.flipW, Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.sub_apply, hf, add_sub_add_right_eq_sub]
  rw [eq]
  exact nNormal hd (nForce hd (fun _ hu => nMinimum n hd rfl hu))

#print axioms nearest_normal
end SC92
end
