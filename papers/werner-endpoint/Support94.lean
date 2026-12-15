import Bridge94
open Matrix Finset Complex
open scoped ComplexConjugate
noncomputable section
namespace W93
variable {A I D : Type} [DecidableEq D] [Fintype I] [Fintype A] [Fintype D] [DecidableEq I]

theorem rowSupportEndpoint (x : A → Word I D) (hx : frame x) (hcap : capacity x)
    (C : Matrix (Word I D) (Word I D) ℂ) (hc : C.rank ≤ 2)
    (hs : ∀ u v, u ∉ Set.range x → C u v = 0) :
    0 ≤ form id C := by
  classical
  let b : Pair A I D → Pair (Word I D) I D := fun p => (x p.1,p.2)
  have hi : Function.Injective b := by
    intro p q e
    have h := congrArg Prod.fst e
    have h' := congrArg Prod.snd e
    exact Prod.ext (hx.1 h) h'
  let S := Finset.univ.image b
  have hz (p : Pair (Word I D) I D) (hp : p ∉ S) : C p.1 p.2 = 0 := by
    apply hs
    rintro ⟨a,ha⟩
    exact hp (mem_image.mpr ⟨(a,p.2), mem_univ _, Prod.ext ha rfl⟩)
  let m := fun p q : Pair (Word I D) I D => kernel id p q * (conj (C p.1 p.2) * C q.1 q.2).re
  have he : form id C = form x (C.submatrix x id) := by
    change (∑ p, ∑ q, m p q) = _
    calc
      _ = ∑ p ∈ S, ∑ q, m p q := by
        symm
        apply Finset.sum_subset (subset_univ _)
        intro p _ hp
        simp [m,hz p hp]
      _ = ∑ p ∈ S, ∑ q ∈ S, m p q := by
        refine sum_congr rfl fun p _ => ?_
        symm
        apply Finset.sum_subset (subset_univ _)
        intro q _ hq
        simp [m,hz q hq]
      _ = _ := by
        unfold S
        rw [sum_image hi.injOn]
        apply Finset.sum_congr rfl
        intro p _
        rw [sum_image hi.injOn]
        rfl
  rw [he]
  exact weightedEndpoint x hx hcap _ ((C.rank_submatrix_le _ _).trans hc)

theorem transposeForm (C : Matrix (Word I D) (Word I D) ℂ) :
    form id C.transpose = form id C := by
  classical
  let e := Equiv.prodComm (Word I D) (Word I D)
  have he (p q : Word I D × Word I D) :
      kernel id p q = kernel id (e p) (e q) := by
    unfold kernel
    apply prod_congr rfl
    intro a _
    change localEntry (p.1 a) (p.2 a) (q.1 a) (q.2 a) =
      localEntry (p.2 a) (p.1 a) (q.2 a) (q.1 a)
    simp only [localEntry, and_comm, eq_comm]
  unfold form
  apply Fintype.sum_equiv e
  intro p
  apply Fintype.sum_equiv e
  intro q
  rw [he]
  rfl

theorem columnSupportEndpoint (x : A → Word I D) (hx : frame x) (hcap : capacity x)
    (C : Matrix (Word I D) (Word I D) ℂ) (hc : C.rank ≤ 2)
    (hs : ∀ u v, v ∉ Set.range x → C u v = 0) :
    0 ≤ form id C := by
  rw [← transposeForm C]
  exact rowSupportEndpoint x hx hcap _ (by rw [Matrix.rank_transpose]; exact hc)
    (fun u v h => hs v u h)

#print axioms rowSupportEndpoint
#print axioms transposeForm
#print axioms columnSupportEndpoint
end W93
end
