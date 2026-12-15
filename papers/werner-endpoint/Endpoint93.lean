import Separate93
import Entry93
import Charge93
import Fiber93
import Rank93
open Matrix Finset Complex
open scoped ComplexConjugate
noncomputable section
namespace W93

variable {A I D : Type} [DecidableEq D] [Fintype I]

theorem real_lower (k w : ℝ) (h : |k| = w) (u v : ℂ) :
    -(w * (‖u‖ * ‖v‖)) ≤ k * (conj u * v).re := by
  have b : |(conj u * v).re| ≤ ‖u‖ * ‖v‖ := by
    simpa only [norm_mul, norm_conj] using Complex.abs_re_le_norm (conj u * v)
  apply (abs_le.mp (show |k * (conj u * v).re| ≤ w * (‖u‖ * ‖v‖) from ?_)).1
  rw [abs_mul, ← h]
  exact mul_le_mul_of_nonneg_left b (abs_nonneg k)

open Classical in
def budget (x : A → Word I D) (l : Tag I D) : ℝ :=
  if active x l then weight l else 0

variable [Fintype A] [Fintype D] [DecidableEq I]

/-- Quadratic form for the row compression of (2I − |Ω⟩⟨Ω|) to any tensor power.
    The column side runs over the entire computational basis. -/
def form (x : A → Word I D) (C : Matrix A (Word I D) ℂ) : ℝ :=
  ∑ p : Pair A I D, ∑ q : Pair A I D,
    kernel x p q * (conj (C p.1 p.2) * C q.1 q.2).re

theorem rankTwoEndpoint (x : A → Word I D) (hx : separated x)
    (C : Matrix A (Word I D) ℂ) (hc : C.rank ≤ 2) : 0 ≤ form x C := by
  classical
  let f := fun p : Pair A I D => weight (label x p) * ‖C p.1 p.2‖^2
  let m := fun p q : Pair A I D => kernel x p q * (conj (C p.1 p.2) * C q.1 q.2).re
  let g := fun p q : Pair A I D => if p = q then (0:ℝ) else m p q
  let s := fun p q : Pair A I D => if label x p = label x q then budget x (label x p) *
    (2 * ‖C p.1 q.2‖^2 - ‖C p.1 p.2‖ * ‖C q.1 q.2‖) else 0
  have hw (l : Tag I D) : 0 ≤ weight l := by unfold weight; positivity
  have hf (p : Pair A I D) : 0 ≤ f p := mul_nonneg (hw _) (sq_nonneg _)
  have hb (l : Tag I D) : 0 ≤ budget x l := by
    unfold budget
    split
    · apply hw
    · exact le_rfl
  have hs : 0 ≤ ∑ p, ∑ q, s p q :=
    fiberBound C hc (label x) (budget x) hb (fun _ _ _ => diagBound)
  have eq (p q : Pair A I D) : m p q = (if p = q then f p else 0) + g p q := by
    by_cases h : p = q
    · subst q
      simp only [g,m,f,kernel_diag,ite_true,add_zero]
      rw [mul_comm (conj (C p.1 p.2)),Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
    · simp [g,h]
  have decomp : form x C = (∑ p, f p) + ∑ p, ∑ q, g p q := by
    change (∑ p, ∑ q, m p q) = _
    simp_rw [eq,Finset.sum_add_distrib]
    simp
  rw [decomp]
  refine charge (good x) cross f g s hf (fun _ _ _ _ => cross_inj hx) ?_ hs
  intro p q
  by_cases e : label x p = label x q
  · by_cases ne : p = q
    · subst q
      by_cases ha : active x (label x p)
      · simp only [s,g,budget,good,ha,ite_true,true_and,cross,f,zero_add]
        exact le_of_eq (by ring)
      · simp [s,g,budget,good,ha]
    · have ha : active x (label x p) := ⟨p,q,rfl,e.symm,ne⟩
      have hgood : good x p q := ⟨e,ha⟩
      have k := real_lower _ _ (kernel_abs x e) (C p.1 p.2) (C q.1 q.2)
      have a := mul_le_mul_of_nonneg_right (cross_weight hx e ne) (sq_nonneg ‖C p.1 q.2‖)
      simp only [s,ite_eq_left e,budget,ite_eq_left ha,g,ite_eq_right ne,ite_eq_left hgood,m,f]
      change _ ≤ _ + weight (label x (cross p q)) * ‖C p.1 q.2‖ ^ 2
      linarith only [k,a]
  · have ne : p ≠ q := fun h => e (congrArg (label x) h)
    have ng : ¬ good x p q := fun h => e h.1
    simp [s,g,e,ne,ng,m,kernel_zero x e]

#check rankTwoEndpoint
#print axioms rankTwoEndpoint
#print separated
#print form
#print kernel
#print localEntry
end W93
end
