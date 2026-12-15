import Rank89
open Matrix
open scoped MatrixOrder ComplexOrder
open Complex Finset
open scoped ComplexConjugate
noncomputable section
namespace SC89
set_option maxHeartbeats 1800000
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

omit [DecidableEq A] in
theorem q_dot (M : Matrix A A ℂ) (x : A → ℂ) : q M x = star x ⬝ᵥ M *ᵥ x := by
  simp only [q, mulVec, dotProduct, Pi.star_apply, star_def,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [DecidableEq A] in
theorem rotate_q (M U : Matrix A A ℂ) (x : A → ℂ) :
    q M (U *ᵥ x) = q (Uᴴ*M*U) x := by
  rw [q_dot,q_dot,star_mulVec,← dotProduct_mulVec,mulVec_mulVec,mulVec_mulVec, Matrix.mul_assoc]

theorem avg_rot (M N U : Matrix A A ℂ) (hu : U * Uᴴ = 1) :
    avg (fun x => q M (U *ᵥ x) * q N (U *ᵥ x)) = avg (fun x => q M x * q N x) := by
  simp only [rotate_q, bilinear]
  have tr (L : Matrix A A ℂ) : (Uᴴ * L * U).trace = L.trace := by
    rw [trace_mul_cycle,hu,one_mul]
  rw [tr,tr,← Matrix.mul_assoc, ← Matrix.mul_assoc,Matrix.mul_assoc (Uᴴ*M) U Uᴴ,
    hu,mul_one, Matrix.mul_assoc Uᴴ M N,tr]

omit [DecidableEq B] in
theorem invariance (W : Matrix (A × B) (A × B) ℂ) (U : Matrix A A ℂ) (hu : U * Uᴴ = 1) :
    avg (fun x => G (comp W (U *ᵥ x))) = avg (fun x => G (comp W x)) := by
  simp only [G,avgSub,compress_trace,avg_rot _ _ _ hu]
  congr 1
  change avg (fun x => ∑ s, ∑ t, q (sl W s t) (U *ᵥ x) * q (sl W t s) (U *ᵥ x)) =
    avg (fun x => ∑ s, ∑ t, q (sl W s t) x * q (sl W t s) x)
  simp only [avgSum, avg_rot _ _ _ hu]

theorem direction (x : A → ℂ) (hx : x ≠ 0) :
    ∃ (U : Matrix A A ℂ) (i : A) (a : ℂ), U * Uᴴ = 1 ∧ a ≠ 0 ∧ U *ᵥ d i = a • x := by
  let P := vecMulVec x (star x)
  have hp : P.IsHermitian := (posSemidef_vecMulVec_self_star x).isHermitian
  have hn : P ≠ 0 := by
    intro h
    apply hx
    apply dotProduct_star_self_eq_zero.mp
    rw [dotProduct_comm, ←trace_vecMulVec, show vecMulVec x (star x) = 0 from h, trace_zero]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (mt hp.eigenvalues_eq_zero_iff.mp hn)
  let U : Matrix A A ℂ := hp.eigenvectorUnitary
  let v := (hp.eigenvectorBasis i).ofLp
  have hv : v ≠ 0 := by
    intro hv
    apply (hp.eigenvectorBasis.orthonormal.ne_zero i)
    exact PiLp.ext fun j => congrFun hv j
  let r : ℂ := RCLike.ofReal (hp.eigenvalues i)
  have hr : r ≠ 0 := by simpa [r] using hi
  let b := star x ⬝ᵥ v
  have ve : P *ᵥ v = r • v := by
    simpa [r,v,Complex.real_smul] using hp.mulVec_eigenvectorBasis i
  have vb : P *ᵥ v = b • x := by
    rw [show P = _ from rfl,vecMulVec_mulVec]
    funext j
    change x j * b = b * x j
    ring
  have va : v = (r⁻¹ * b) • x := by
    rw [mul_smul,←vb,ve,inv_smul_smul₀ hr]
  refine ⟨U,i,r⁻¹*b,hp.eigenvectorUnitary.property.2,?_,?_⟩
  · intro eq
    exact hv (by rw [va,eq,zero_smul])
  · have hd : d i = Pi.single i (1:ℂ) := by ext j; simp [d, Pi.single_apply,eq_comm]
    rw [hd,←va]
    exact hp.eigenvectorUnitary_mulVec i

omit [DecidableEq A] [DecidableEq B] in
theorem scale (W : Matrix (A × B) (A × B) ℂ) (x : A → ℂ) (a : ℂ) :
    G (comp W (a • x)) = (conj a * a)^2 * G (comp W x) := by
  have eq : comp W (a • x) = (conj a * a) • comp W x := by
    ext i j
    simp only [comp,of_apply,q,Pi.smul_apply, smul_eq_mul, map_mul,Matrix.smul_apply,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [eq]
  simp only [G, trace_smul, smul_mul_assoc, mul_smul_comm, smul_eq_mul]
  ring

theorem uniform_one (W : Matrix (A × B) (A × B) ℂ)
    (p : ∀ x, (comp W x).PosSemidef)
    (h : avg (fun x => G (comp W x)) = 0) (x : A → ℂ) : (comp W x).rank ≤ 1 := by
  apply (rankCriterion (p x)).2.mp
  by_cases hx : x = 0
  · subst x
    simpa using scale W 0 0
  obtain ⟨U,i,a,hu,ha,huv⟩ := direction x hx
  have z := equality_basis (fun y => G (comp W (U *ᵥ y)))
    (fun y => (rankCriterion (p _)).1) ((invariance W U hu).trans h) i
  rw [huv,scale] at z
  exact (mul_eq_zero.mp z).resolve_left (by simp [ha])

theorem uniform_both (W : Matrix (A × B) (A × B) ℂ)
    (p : ∀ x, (comp W x).PosSemidef) (q' : ∀ y, (comp (flipW W) y).PosSemidef)
    (h : W.trace*W.trace=(W*W).trace) :
    (∀ x, (comp W x).rank ≤ 1) ∧ (∀ y, (comp (flipW W) y).rank ≤ 1) := by
  obtain ⟨ha,hb⟩ := two_zero W p q' (sub_eq_zero.mpr h)
  exact ⟨uniform_one W p ha, uniform_one (flipW W) q' hb⟩

#print axioms direction
#print axioms invariance
#print axioms uniform_both
end SC89
