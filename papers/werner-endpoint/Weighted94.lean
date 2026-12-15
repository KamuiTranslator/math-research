import Cost94
open Matrix Finset Complex
open scoped ComplexConjugate
noncomputable section
namespace W93
variable {A I D : Type} [DecidableEq D] [Fintype I] [Fintype A] [Fintype D] [DecidableEq I]

theorem weightedEndpoint (x : A → Word I D) (hx : frame x) (hcap : capacity x)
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
  suffices hbnd : ∀ p q : Pair A I D, s p q ≤ g p q +
      (if good x p q then allowance x (cross p q) q.1 * f (cross p q) else 0) by
    have h := hs.trans (sum_le_sum fun p _ => sum_le_sum fun q _ => hbnd p q)
    simp only [sum_add_distrib] at h
    rw [add_comm]
    exact h.trans (add_le_add le_rfl (allocate x hcap f hf))
  intro p q
  by_cases e : label x p = label x q
  · by_cases ne : p = q
    · subst q
      by_cases ha : active x (label x p)
      · have had : allowance x (cross p p) p.1 = 1 := by
          change allowance x p p.1 = 1
          simp [allowance,ha]
        simp only [s,g,budget,good,ha,ite_true,true_and,had,one_mul,zero_add]
        unfold f cross
        simp only [Prod.mk.eta]
        exact le_of_eq (by ring)
      · simp [s,g,budget,good,ha]
    · have ha : active x (label x p) := ⟨p,q,rfl,e.symm,ne⟩
      have hgood : good x p q := ⟨e,ha⟩
      have k := real_lower _ _ (kernel_abs x e) (C p.1 p.2) (C q.1 q.2)
      have a : allowance x (cross p q) q.1 * f (cross p q) =
          2 * weight (label x p) * ‖C p.1 q.2‖^2 := by
        unfold f
        rw [← mul_assoc,cross_exact hx e ne]
        rfl
      simp only [s,ite_eq_left e,budget,ite_eq_left ha,g,ite_eq_right ne,ite_eq_left hgood,m,a]
      linarith only [k]
  · have ne : p ≠ q := fun h => e (congrArg (label x) h)
    have ng : ¬ good x p q := fun h => e h.1
    simp [s,g,e,ne,ng,m,kernel_zero x e]

#check weightedEndpoint
#print axioms weightedEndpoint
#print frame
#print capacity
#print share
#print within
#print distW
end W93
end
