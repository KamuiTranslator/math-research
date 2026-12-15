import SLib92
import HS92

open Matrix Finset
open scoped ComplexConjugate
noncomputable section
namespace SC92

variable {A : Type} [Fintype A] [DecidableEq A]

namespace OffProof

private theorem flip_left (X : Op A) (i j : A × A) :
    (F A * X) i j = X i.swap j := by
  have eq (k : A × A) : i = k.swap ↔ k = i.swap :=
    ⟨fun h => by rw [h, Prod.swap_swap], fun h => by rw [h, Prod.swap_swap]⟩
  simp only [Matrix.mul_apply, F, Matrix.of_apply, eq, ite_mul, one_mul, zero_mul,
    Fintype.sum_ite_eq']

private theorem flip_both (X : Op A) :
    F A * X * F A = SC89.flipW X := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [flip_left]
  simp only [F, Matrix.of_apply, mul_ite, mul_one, mul_zero,
    Fintype.sum_ite_eq', SC89.flipW]

private theorem hs_flip (X : Op A) : hs (F A * X) = hs X := by
  unfold hs hs2
  simp only [flip_left, Fintype.sum_prod_type, Prod.swap_prod_mk]
  rw [sum_comm]

/-- The component invariant under simultaneous exchange is exactly quadratic. -/
theorem even_error {P : Op A} (hp : P * P = P) :
    let D := P - p0 A
    D - off D = F A * (D * D) := by
  intro D
  have ff : F A * F A = 1 := by
    ext i j
    rw [flip_left, Matrix.one_apply]
    have eq : i.swap = j.swap ↔ i = j :=
      ⟨fun h => by simpa using congrArg Prod.swap h, fun h => by rw [h]⟩
    simp only [F, Matrix.of_apply, eq]
  have reflect : F A - (2 : ℂ) • D = 1 - (2 : ℂ) • P := by
    unfold D p0
    rw [smul_sub, smul_inv_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]
    abel
  have invol : (F A - (2 : ℂ) • D) * (F A - (2 : ℂ) • D) = 1 := by
    rw [reflect]
    simp only [two_smul, sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one, hp]
    abel
  have quad : F A * D + D * F A = D * D + D * D := by
    have hz : (2 : ℂ) • (F A * D + D * F A - (D * D + D * D)) = 0 := by
      calc
        _ = 1 - (F A - (2 : ℂ) • D) * (F A - (2 : ℂ) • D) := by
          simp only [two_smul, sub_mul, mul_sub, add_mul, mul_add, ff]
          abel
        _ = 0 := by rw [invol, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left (by norm_num))
  have twice := congrArg (fun X => F A * X) quad
  change F A * (F A * D + D * F A) = F A * (D * D + D * D) at twice
  rw [mul_add, ← mul_assoc, ff, one_mul, ← mul_assoc, flip_both, mul_add] at twice
  have hz : (2 : ℂ) • (D - off D - F A * (D * D)) = 0 := by
    unfold off
    rw [smul_sub, smul_sub, smul_inv_smul₀ (by norm_num : (2 : ℂ) ≠ 0),
      two_smul, two_smul, ← twice]
    abel
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left (by norm_num))

omit [DecidableEq A] in
private theorem q_sub (X Y : Op A) (x y : A → ℂ) :
    prodQ (X - Y) x y = prodQ X x y - prodQ Y x y := by
  simp only [prodQ, SC89.q, Matrix.sub_apply, mul_sub, sum_sub_distrib, Complex.sub_re]

omit [DecidableEq A] in
private theorem dot_self (x : A → ℂ) (hx : vsq x = 1) : star x ⬝ᵥ x = 1 := by
  rw [← Complex.ofReal_one, ← hx]
  simp only [vsq, Complex.ofReal_sum, dotProduct, Pi.star_apply, Complex.star_def]
  exact sum_congr rfl fun i _ => by rw [mul_comm, Complex.mul_conj]

private theorem p0_orth (x y : A → ℂ) (hx : vsq x = 1) (hy : vsq y = 1)
    (ho : (star x ⬝ᵥ y) * (star y ⬝ᵥ x) = 0) :
    prodQ (p0 A) x y = 1 / 2 := by
  let v : A × A → ℂ := fun i => x i.1 * y i.2
  have fv : F A *ᵥ v = fun i => y i.1 * x i.2 := by
    funext i
    have eq (k : A × A) : i = k.swap ↔ k = i.swap :=
      ⟨fun h => by rw [h, Prod.swap_swap], fun h => by rw [h, Prod.swap_swap]⟩
    simp only [mulVec, dotProduct, F, Matrix.of_apply, eq, ite_mul, one_mul, zero_mul,
      Fintype.sum_ite_eq', v, Prod.fst_swap, Prod.snd_swap]
    rw [mul_comm]
  have split (z w : A → ℂ) :
      star v ⬝ᵥ (fun i => z i.1 * w i.2) = (star x ⬝ᵥ z) * (star y ⬝ᵥ w) := by
    simp only [dotProduct, v, Pi.star_apply, star_mul, Fintype.sum_prod_type, Finset.sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have vn : star v ⬝ᵥ v = 1 := by
    change star v ⬝ᵥ (fun i => x i.1 * y i.2) = 1
    rw [split, dot_self x hx, dot_self y hy, one_mul]
  change (SC89.q (p0 A) v).re = _
  rw [SC89.q_dot, p0, smul_mulVec, sub_mulVec, one_mulVec, dotProduct_smul,
    smul_eq_mul, dotProduct_sub, vn, fv, split, ho]
  norm_num

omit [DecidableEq A] in
private theorem off_swap (D : Op A) (x y : A → ℂ) :
    prodQ (off D) y x = -prodQ (off D) x y := by
  have neg (i j : A × A) : off D i.swap j.swap = -off D i j := by
    simp only [off, Matrix.smul_apply, Matrix.sub_apply, SC89.flipW, Matrix.of_apply,
      Prod.swap_swap, smul_eq_mul]
    ring
  apply Eq.trans _ (Complex.neg_re _)
  apply congrArg Complex.re
  simp only [SC89.q, Fintype.sum_prod_type, ← sum_neg_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  have n : off D (j, i) (l, k) = -off D (i, j) (k, l) := neg (i,j) (k,l)
  rw [n, mul_comm (y j) (x i), mul_comm (y l) (x k), mul_neg]

end OffProof

open OffProof

/-- For a projection near the reference, the exchange-odd part controls the
distance up to quadratic error. Reversing the two factors gives the lower bound. -/
theorem off_bound {P : Op A} (hp : proj P) {e : ℝ} (he : excess P e) :
    let D := P - p0 A
    hs D ≤ hs (off D) + (hs D)^2 ∧ orthCtl (off D) (e/2 + (hs D)^2) := by
  intro D
  have small : hs (D - off D) ≤ (hs D)^2 := by
    have err : D - off D = F A * (D * D) := even_error hp.2.1
    rw [err, hs_flip, pow_two]
    exact hs_mul D D
  constructor
  · have tri := hs_tri (off D) (D - off D)
    rw [add_sub_cancel] at tri
    exact tri.trans (add_le_add_right small _)
  · have upper (x y : A → ℂ) (hx : vsq x = 1) (hy : vsq y = 1)
        (ho : (star x ⬝ᵥ y) * (star y ⬝ᵥ x) = 0) :
        prodQ (off D) x y ≤ e / 2 + (hs D)^2 := by
      have z := (abs_le.mp ((hs_prodQ (D - off D) x y hx hy).trans small)).1
      have qd : prodQ D x y = prodQ P x y - 1 / 2 := by
        rw [show D = P - p0 A from rfl, q_sub, p0_orth x y hx hy ho]
      rw [q_sub, qd] at z
      linarith only [z, he.2 x y hx hy]
    intro x y hx hy ho
    have hi := upper x y hx hy (by rw [ho, zero_mul])
    have lo := upper y x hy hx (by rw [ho, mul_zero])
    rw [off_swap D x y] at lo
    exact abs_le.mpr ⟨neg_le.mp lo, hi⟩

#print axioms off_bound
end SC92
end
