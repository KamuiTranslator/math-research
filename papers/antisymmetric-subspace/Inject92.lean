import KSZ92
open Matrix Complex Finset
open scoped ComplexConjugate
noncomputable section
namespace SC92
variable {A : Type} [Fintype A]

private theorem prod_adj (Y : Op A) (x y : A → ℂ) :
    prodQ Yᴴ x y = prodQ Y x y := by
  let z : A × A → ℂ := fun i => x i.1 * y i.2
  have e : SC89.q Yᴴ z = conj (SC89.q Y z) := by
    simp only [SC89.q, conjTranspose_apply, Complex.star_def, map_sum,
      map_mul, starRingEnd_self_apply]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  change (SC89.q Yᴴ z).re = _
  rw [e, Complex.conj_re]
  rfl

private theorem prod_flip (Y : Op A) (x y : A → ℂ) :
    prodQ (SC89.flipW Y) x y = prodQ Y y x := by
  unfold prodQ
  apply congrArg Complex.re
  simp only [SC89.q, Fintype.sum_prod_type, SC89.flipW, Matrix.of_apply, Prod.swap_prod_mk]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  rw [mul_comm (x j) (y i), mul_comm (x l) (y k)]

private theorem prod_diff (Y : Op A) (x y : A → ℂ) :
    prodQ (diff Y) x y = prodQ Y x y + prodQ Y x y - prodQ Y y x - prodQ Y y x := by
  calc
    _ = prodQ Y x y + prodQ Yᴴ x y - prodQ (SC89.flipW Y) x y -
        prodQ (SC89.flipW Yᴴ) x y := by
      simp only [prodQ, diff, SC89.q, Matrix.add_apply, Matrix.sub_apply, mul_add, mul_sub,
        sum_add_distrib, sum_sub_distrib, Complex.add_re, Complex.sub_re]
    _ = _ := by rw [prod_flip, prod_flip, prod_adj, prod_adj]

variable [DecidableEq A]

private def cut (I : Finset A) (x : A → ℂ) (i : A) : ℂ :=
  if i ∈ I then x i else 0

private theorem cut_le (I : Finset A) (x : A → ℂ) : vsq (cut I x) ≤ vsq x := by
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i ∈ I
  · simp [cut, hi]
  · simpa [cut, hi] using Complex.normSq_nonneg (x i)

private theorem prod_mask (X : Op A) (I J K L : Finset A) (x y : A → ℂ) :
    prodQ (mask X I J K L) x y =
      (form4 X (cut I (star x)) (cut J (star y)) (cut K x) (cut L y)).re := by
  unfold prodQ
  apply congrArg Complex.re
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hi : i.1 ∈ I <;> by_cases hj : i.2 ∈ J <;>
    by_cases hk : j.1 ∈ K <;> by_cases hl : j.2 ∈ L <;>
    simp [mask, cut, hi, hj, hk, hl, Complex.star_def, mul_assoc]

theorem mask_small (X : Op A) {b : ℝ}
    (h : ∀ a u c d : A → ℂ, vsq a ≤ 1 → vsq u ≤ 1 → vsq c ≤ 1 → vsq d ≤ 1 →
      ‖form4 X a u c d‖ ≤ b) (I J K L : Finset A) :
    allCtl (diff (mask X I J K L)) (4*b) := by
  have small (x y : A → ℂ) (hx : vsq x = 1) (hy : vsq y = 1) :
      |prodQ (mask X I J K L) x y| ≤ b := by
    have cs (z : A → ℂ) : vsq (star z) = vsq z := by
      simp only [vsq, Pi.star_apply, Complex.star_def, Complex.normSq_conj]
    rw [prod_mask]
    exact (Complex.abs_re_le_norm _).trans (h _ _ _ _
      ((cut_le I (star x)).trans (cs x ▸ hx.le))
      ((cut_le J (star y)).trans (cs y ▸ hy.le))
      ((cut_le K x).trans hx.le) ((cut_le L y).trans hy.le))
  intro x y hx hy
  have ab := abs_le.mp (small x y hx hy)
  have ba := abs_le.mp (small y x hy hx)
  rw [prod_diff]
  exact abs_le.mpr ⟨by linarith only [ab.1, ba.2], by linarith only [ab.2, ba.1]⟩

#print axioms mask_small
end SC92
end
