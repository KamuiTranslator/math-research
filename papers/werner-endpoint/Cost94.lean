import Words94
open Matrix Finset
noncomputable section
namespace W93
variable {A I D : Type} [DecidableEq D] {x : A → Word I D} {p q r : Pair A I D}

theorem frame_inactive (hx : frame x) (e : label x p = label x q) (ne : p ≠ q) :
    ¬ active x (label x (cross p q)) := by
  have hi : p.1 ≠ q.1 := fun h => ne (row_ext e h)
  have single (u : Pair A I D) (hu : label x u = label x (cross p q)) : cross p q = u := by
    apply row_ext hu.symm
    change p.1 = u.1
    by_contra hp
    have at_diff (a : I) (ha : x p.1 a ≠ x q.1 a) : x p.1 a = x u.1 a := by
      have z : x p.1 a ≠ q.2 a := by rw [← diff_match e ha]; exact ha
      exact (mismatch hu.symm z).1
    by_cases hq : q.1 = u.1
    · apply hi
      apply hx.1
      funext a
      by_contra h
      exact h ((at_diff a h).trans (congrFun (congrArg x hq.symm) a))
    · obtain ⟨a,ha,hb⟩ := hx.2 _ _ _ hi hp hq
      exact hb (at_diff a ha)
  rintro ⟨a,b,ha,hb,hab⟩
  exact hab ((single a ha).symm.trans (single b hb))

variable [Fintype I]

theorem cross_factor (e : label x p = label x q) :
    weight (label x (cross p q)) = weight (label x p) * (2:ℝ)^distW (x p.1) (x q.1) := by
  classical
  let s := univ.filter fun a => label x p a ≠ none
  let t := univ.filter fun a => x p.1 a ≠ x q.1 a
  have hd : Disjoint s t := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    have hm : x p.1 a ≠ p.2 a := by simpa [s,label] using ha
    exact (mem_filter.mp hb).2 (mismatch e hm).1
  have hh : (univ.filter fun a => label x (cross p q) a ≠ none) = s ∪ t := by
    ext a
    simp only [s,t,mem_union,mem_filter,mem_univ,true_and]
    by_cases h : x p.1 a = p.2 a
    · have hq : x q.1 a = q.2 a := by
        by_contra k
        have r := mismatch e.symm k
        exact k (r.1.trans (h.trans r.2.symm))
      simp [label,cross,h,hq]
    · have hp : x p.1 a ≠ q.2 a := by rwa [← (mismatch e h).2]
      simp [label,cross,h,hp]
  unfold weight
  rw [hh,card_union_of_disjoint hd,pow_add]
  rfl

open Classical in
def allowance (x : A → Word I D) (r : Pair A I D) (j : A) : ℝ :=
  if active x (label x r) then (if r.1 = j then 1 else 0) else share x r.1 r.2 j

theorem allowance_nonneg (r : Pair A I D) (j : A) : 0 ≤ allowance x r j := by
  unfold allowance share
  split <;> split <;> positivity

theorem total_allowance [Fintype A] (hc : capacity x) (r : Pair A I D) :
    ∑ j, allowance x r j ≤ 1 := by
  classical
  by_cases ha : active x (label x r)
  · simp [allowance,ha]
  · simpa only [allowance,ite_eq_right ha] using hc r.1 r.2

theorem cross_exact (hx : frame x) (e : label x p = label x q) (ne : p ≠ q) :
    allowance x (cross p q) q.1 * weight (label x (cross p q)) = 2 * weight (label x p) := by
  have h : within x p.1 q.2 q.1 := by
    refine ⟨fun h => ne (row_ext e h),fun a => ?_⟩
    by_cases h : x p.1 a = x q.1 a
    · exact Or.inl h.symm
    · exact Or.inr (diff_match e h)
  rw [allowance, ite_eq_right (frame_inactive hx e ne), cross_factor e]
  change share x p.1 q.2 q.1 * _ = _
  rw [share, ite_eq_left h]
  field_simp

open Classical in
theorem allocate [Fintype A] [Fintype D] [DecidableEq I]
    (x : A → Word I D) (hc : capacity x)
    (f : Pair A I D → ℝ) (hf : ∀ p, 0 ≤ f p) :
    (∑ p, ∑ q, if good x p q then allowance x (cross p q) q.1 * f (cross p q) else 0) ≤
    ∑ p, f p := by
  classical
  let S : Finset (Pair A I D × Pair A I D) := univ.filter fun a => good x a.1 a.2
  let phi : Pair A I D × Pair A I D → Pair A I D × A := fun a => (cross a.1 a.2,a.2.1)
  let cost : Pair A I D × A → ℝ := fun a => allowance x a.1 a.2 * f a.1
  have hi : Set.InjOn phi (↑S : Set (Pair A I D × Pair A I D)) := by
    rintro ⟨p,q⟩ ha ⟨r,t⟩ hb eq
    have e : cross p q = cross r t := congrArg Prod.fst eq
    have hj := congrArg Prod.snd eq
    have hy := congrArg Prod.snd e
    have hrow := congrArg Prod.fst e
    have hqt : q = t := Prod.ext hj hy
    subst t
    have h₁ : good x p q := (mem_filter.mp ha).2
    have h₂ : good x r q := (mem_filter.mp hb).2
    exact Prod.ext (row_ext (h₁.1.trans h₂.1.symm) hrow) rfl
  calc
    _ = ∑ a ∈ S, cost (phi a) := by simp only [S,phi,cost,sum_filter,Fintype.sum_prod_type]
    _ = ∑ a ∈ S.image phi, cost a := (sum_image hi).symm
    _ ≤ ∑ a, cost a := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun a _ _ => mul_nonneg (allowance_nonneg _ _) (hf _))
    _ ≤ _ := by
      rw [Fintype.sum_prod_type]
      apply sum_le_sum
      intro r _
      change (∑ j, allowance x r j * f r) ≤ f r
      rw [← sum_mul]
      exact mul_le_of_le_one_left (hf r) (total_allowance hc r)

#print axioms allocate
#print axioms cross_exact
end W93
end
