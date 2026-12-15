import Base93
open Matrix Finset
noncomputable section
namespace W93
variable {A I D : Type} [DecidableEq D] {x : A → Word I D}
variable {p q r t : Pair A I D}

theorem mismatch (h : label x p = label x q) {a : I} (hp : x p.1 a ≠ p.2 a) :
    x p.1 a = x q.1 a ∧ p.2 a = q.2 a := by
  have e := congrFun h a
  by_cases hq : x q.1 a = q.2 a
  · simp [label, hp,hq] at e
  · simpa [label,hp,hq] using e

theorem row_ext (h : label x p = label x q) (h1 : p.1 = q.1) : p = q := by
  refine Prod.ext h1 ?_
  funext a
  by_cases hp : x p.1 a = p.2 a
  · by_cases hq : x q.1 a = q.2 a
    · rw [← hp, ← hq, h1]
    · exact (mismatch h.symm hq).2.symm
  · exact (mismatch h hp).2

theorem diff_match (h : label x p = label x q) {a : I} (hd : x p.1 a ≠ x q.1 a) :
    x q.1 a = q.2 a := by
  by_contra he
  exact hd (mismatch h.symm he).1.symm

theorem differs (hx : separated x) (h : label x p = label x q) (ne : p ≠ q) :
    ∃ a, x p.1 a ≠ x q.1 a := by
  by_contra! h0
  exact ne (row_ext h (hx.1 (funext h0)))

theorem cross_single (hx : separated x) (h : label x p = label x q) (ne : p ≠ q)
    (hz : label x (cross p q) = label x r) : cross p q = r := by
  apply row_ext hz
  change p.1 = r.1
  by_contra hr
  have at_diff (a : I) (ha : x p.1 a ≠ x q.1 a) : x p.1 a = x r.1 a := by
    have z : x p.1 a ≠ q.2 a := by rw [← diff_match h ha]; exact ha
    exact (mismatch hz z).1
  by_cases hqr : q.1 = r.1
  · obtain ⟨a,ha⟩ := differs hx h ne
    exact ha (by rw [hqr]; exact at_diff a ha)
  · obtain ⟨a,ha,hb,_⟩ := hx.2 _ _ _ (fun e => ne (row_ext h e)) hr hqr
    exact hb (at_diff a ha)

theorem cross_inactive (hx : separated x) (h : label x p = label x q) (ne : p ≠ q) :
    ¬ active x (label x (cross p q)) := by
  rintro ⟨i,j,hi,hj,hij⟩
  exact hij ((cross_single hx h ne hi.symm).symm.trans (cross_single hx h ne hj.symm))

theorem cross_inj (hx : separated x) (h : good x p q) (k : good x r t)
    (e : cross p q = cross r t) : p = r ∧ q = t := by
  have h1 := congrArg Prod.fst e
  change p.1 = r.1 at h1
  have h2 := congrArg Prod.snd e
  change q.2 = t.2 at h2
  by_cases hp : p = q
  · subst q
    have hr : r = t := by
      by_contra hn
      apply cross_inactive hx k.1 hn
      rw [← e]
      exact h.2
    subst t
    exact ⟨e,e⟩
  by_cases hr : r = t
  · subst t
    exfalso
    apply cross_inactive hx h.1 hp
    rw [e]
    exact k.2
  have he : q.1 = t.1 := by
    by_contra hqt
    have pq : p.1 ≠ q.1 := fun e => hp (row_ext h.1 e)
    have pt : p.1 ≠ t.1 := fun e => hr (row_ext k.1 (h1.symm.trans e))
    obtain ⟨a,ha,hb,hc⟩ := hx.2 _ _ _ pq pt hqt
    rw [h1] at hb
    exact hc ((diff_match h.1 ha).trans ((congrFun h2 a).trans (diff_match k.1 hb).symm))
  have qt : q = t := Prod.ext he h2
  rw [← qt] at k
  exact ⟨row_ext (h.1.trans k.1.symm) h1,qt⟩

theorem cross_weight [Fintype I] (hx : separated x) (h : label x p = label x q) (ne : p ≠ q) :
    2 * weight (label x p) ≤ weight (label x (cross p q)) := by
  classical
  let s := univ.filter fun a => label x p a ≠ none
  let t := univ.filter fun a => label x (cross p q) a ≠ none
  have ss : s ⊂ t := by
    refine ⟨?_,?_⟩
    · intro a ha
      have hm : x p.1 a ≠ p.2 a := by simpa [s,label] using ha
      have hh : x p.1 a ≠ q.2 a := by rwa [← (mismatch h hm).2]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [cross,label,hh]⟩
    · intro ht
      obtain ⟨a,ha⟩ := differs hx h ne
      have hm : x p.1 a ≠ q.2 a := by rwa [← diff_match h ha]
      have hmem : a ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [cross,label,hm]⟩
      have hp := diff_match h.symm (Ne.symm ha)
      simpa [s,label,hp] using ht hmem
  change 2 * (2:ℝ)^s.card ≤ 2^t.card
  rw [mul_comm,← pow_succ]
  exact pow_le_pow_right₀ (by norm_num) (Finset.card_lt_card ss)

#print axioms cross_inj
#print axioms cross_weight
end W93
end
