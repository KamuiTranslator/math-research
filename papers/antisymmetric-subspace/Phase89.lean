import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset
open Complex Finset
open scoped ComplexConjugate
noncomputable section
namespace SC89
set_option maxHeartbeats 1800000
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
def ph (x : ZMod 4) : ℂ := I ^ x.val
theorem phase (x : ZMod 4) : ph (x + 1) = I * ph x := by
  fin_cases x
  · change I^1 = I * I^0
    simp
  · change I^2 = I * I^1
    simp [pow_two]
  · change I^3 = I * I^2
    simp [pow_succ]
  · change I^0 = I * I^3
    simp [pow_succ]
theorem unit (x : ZMod 4) : conj (ph x) * ph x = 1 := by
  fin_cases x <;> norm_num [ph, ZMod.val, I_mul_I, pow_succ]

def d (i j : A) : ℂ := if i = j then 1 else 0
def phi (x : A → ZMod 4) : A → ℂ := fun i => ph (x i)
def four (x : A → ℂ) (i j k l : A) := conj (x i) * x j * (conj (x k) * x l)
def changeBy (i : A) : A → ZMod 4 := fun t => if i=t then 1 else 0
def multiplier (i t : A) : ℂ := if i=t then I else 1
omit [Fintype A] in
lemma phase_shift (x : A → ZMod 4) (i t : A) :
    phi (x + changeBy i) t = multiplier i t * phi x t := by
  by_cases e : i=t <;> simp [e, phi, changeBy, multiplier, phase]
def avg (f : (A → ℂ) → ℂ) : ℂ :=
  (∑ i : A, f (d i)) + (∑ x : A → ZMod 4, f (phi x)) / (Fintype.card (A → ZMod 4) : ℂ)
theorem unpaired (i j k l u : A) (h : four (multiplier u) i j k l ≠ 1) :
    (∑ x : A → ZMod 4, four (phi x) i j k l) = 0 := by
  let y := ∑ x : A → ZMod 4, four (phi x) i j k l
  have hy : four (multiplier u) i j k l * y = y := by
    unfold y
    rw [Finset.mul_sum]
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight (changeBy u))
      (fun x : A → ZMod 4 => four (phi x) i j k l))
    apply sum_congr rfl
    intro x _
    change _ = four (phi (x + changeBy u)) i j k l
    simp only [four, phase_shift, map_mul]
    ring
  exact (mul_eq_zero.mp (show (four (multiplier u) i j k l - 1)*y=0 by
    rw [sub_mul, hy, one_mul, sub_self])).resolve_left (sub_ne_zero.mpr h)

theorem four_avg (i j k l : A) :
    avg (fun x => four x i j k l) = d i j * d k l + d i l * d k j := by
  have cp : (Fintype.card (A → ZMod 4) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have sq : ∀ (x : A → ZMod 4) (t : A), conj (phi x t) * phi x t = 1 :=
    fun x t => unit (x t)
  have basic : (∑ t : A, four (d t) i j k l) = d i j * d i k * d i l := by
    rw [sum_eq_single i]
    · simp [four,d,apply_ite]
      grind
    · intro t _ h; simp [four, d, h]
    · simp
  have nz : -I ≠ 1 := by intro h; simpa using congrArg Complex.re h
  unfold avg
  dsimp only
  rw [basic]
  by_cases h : i=j
  · subst j
    by_cases q : k=l
    · subst l
      simp only [four, sq, sum_const, card_univ, nsmul_eq_mul, mul_one, div_self cp]
      by_cases e : i=k <;> simp [d, Ne.symm, *]
    · have hu := unpaired i i k l k (by
        by_cases e : k=i <;> simp [four, multiplier, q, e, nz]; grind)
      rw [hu]; simp [d,q]; split_ifs <;> simp_all
  · by_cases e : i=l
    · subst l
      by_cases q : k=j
      · subst k
        have swap (x : A → ZMod 4) : four (phi x) i j j i = 1 := by
          unfold four
          rw [show conj (phi x i) * phi x j * (conj (phi x j) * phi x i) =
              conj (phi x i) * phi x i * (conj (phi x j) * phi x j) by ring, sq, sq, one_mul]
        simp [swap, d, h]
      · have hu := unpaired i j k i k (by
          by_cases e : k=i <;> simp [four, multiplier, q, e, h, nz])
        rw [hu]; simp [d,h,q]
    · have hu := unpaired i j k l i (by
        by_cases g : i=k
        · subst k; simp [four, multiplier, e, h]; norm_num
        · simp [four, multiplier, e, h, g, nz])
      rw [hu]; simp [d,h,e]

#print axioms four_avg
end SC89
