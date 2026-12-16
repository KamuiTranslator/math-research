import CyclicPorts
import Normal
import UndoSwap

namespace KT84.OutputTransport
open H7.Raw H7.Raw.Local KT84.Kernel KT84.UndoSwap KT84.Offsets KT84.CyclicPorts KT84.Normal

theorem index_of_mem {α : Type} {w : List α} {x : α} (h : x ∈ w) : ∃ i : Nat, w[i]? = some x := by
  induction w with
  | nil => simp at h
  | cons a w ih =>
    rcases List.mem_cons.mp h with rfl | hit
    · exact ⟨0,rfl⟩
    · obtain ⟨i,eq⟩ := ih hit
      exact ⟨i+1,eq⟩

theorem opt_ext {α : Type} (a b : List α) (h : ∀ i : Nat, a[i]? = b[i]?) : a=b := by
  induction a generalizing b with
  | nil => cases b with
           | nil => rfl
           | cons x b => have z := h 0; contradiction
  | cons x a ih =>
    cases b with
    | nil => have z := h 0; contradiction
    | cons y b =>
      have eq : x=y := Option.some.inj (h 0)
      have tail := ih b (fun i => h (i+1))
      rw [eq,tail]

theorem split_result {u v : Word} {n m : Nat} {f : Nat → Nat}
    (size : u.length = n+m)
    (read : ∀ i : Nat, v[shift n m i]? = (u[i]?).map (renamed f))
    (back : ∀ a ∈ u, ∀ b ∈ u, f a.name=f b.name → a.name=b.name) : Orbit u v := by
  let a := u.take n
  let b := u.drop n
  have word : a++b = u := List.take_append_drop _ _
  have la : a.length=n := by simp [a,size]
  have lb : b.length=m := by simp [b,size]
  have target : v=(b++a).map (renamed f) := by
    apply opt_ext
    intro i
    let j := shift m n i
    have rev : shift n m j=i := unshift m n i
    have pos := at_cut a b j
    rw [la,lb,rev,word] at pos
    calc
      v[i]? = v[shift n m j]? := congrArg (fun k : Nat => v[k]?) rev.symm
      _ = _ := (read j).trans (by rw [List.getElem?_map,pos])
  have cut : Orbit u (b++a) := word ▸ Orbit.cut a b
  rw [target]
  apply Orbit.chain cut
  apply Orbit.relabel
  intro x hx y hy eq
  have move {z} (inB : z ∈ b++a) : z ∈ u := by
    rw [← word]
    rcases List.mem_append.mp inB with hb | ha
    · exact List.mem_append.mpr (.inr hb)
    · exact List.mem_append.mpr (.inl ha)
  exact back x (move hx) y (move hy) eq

theorem flip_word {d : Diagram} {a b c i : Nat}
    (ha : a < d.visits.length) (hb : b < d.visits.length) (hc : c < d.visits.length) (hi : i < d.visits.length) :
    (decode (flip3 d a b c))[i]? = (decode d)[σ d a b c i]? := by
  have j : σ d a b c i < d.visits.length := switch_bounded ha (switch_bounded hb (switch_bounded hc hi))
  have ie : i < (flip3 d a b c).visits.length := by simpa [flip3] using hi
  have data := read_flip d a b c i hi
  have raw : (flip3 d a b c).visits[i]? = d.visits[σ d a b c i]? := by
    rw [List.getElem?_eq_getElem ie,List.getElem?_eq_getElem j]
    apply congrArg some
    simpa only [KT84.Kernel.get,List.getElem?_eq_getElem ie,List.getElem?_eq_getElem j,
      Option.getD_some] using data
  simp only [decode,List.getElem?_map,raw] <;> rfl

theorem carry_word {d e : Diagram} {l r : Word} {f g : Nat → Nat} {a b c : Nat}
    (src : decode d=l++r) (dst : decode e=(r++l).map (renamed f))
    (back : ∀ x ∈ r++l, g (f x.name)=x.name)
    (ha : a<d.visits.length) (hb : b<d.visits.length) (hc : c<d.visits.length)
    (cost : crossings d = crossings e) :
    Same (flip3 d a b c) (flip3 e (shift l.length r.length a)
      (shift l.length r.length b) (shift l.length r.length c)) := by
  let F := shift l.length r.length
  have lengthD : d.visits.length=l.length+r.length := by simpa [decode] using congrArg List.length src
  have lengthE : e.visits.length=l.length+r.length := by
    simpa [decode,Nat.add_comm] using congrArg List.length dst
  have inside {i} (h : i<d.visits.length) : F i < e.visits.length := by
    rw [lengthE]
    exact bound (lengthD ▸ h)
  let D := flip3 d a b c
  let B := flip3 e (F a) (F b) (F c)
  have ld : (decode D).length = l.length+r.length := by simpa [decode,D,flip3] using lengthD
  have le : (decode B).length = l.length+r.length := by simpa [decode,B,flip3] using lengthE
  have perm_carry (i : Nat) : σ e (F a) (F b) (F c) (F i) = F (σ d a b c i) := by
    simp only [σ,F,carry_swap lengthD lengthE hc,carry_swap lengthD lengthE hb,carry_swap lengthD lengthE ha]
  refine ⟨split_result (n:=l.length) (m:=r.length) (f:=f) ld ?_ ?_,cost⟩
  · intro i
    by_cases hi : i<d.visits.length
    · change (decode B)[F i]? = _
      rw [flip_word (inside ha) (inside hb) (inside hc) (inside hi),perm_carry,
        flip_word ha hb hc hi,visit_cut src dst]
    · have outside : l.length+r.length ≤ i := by omega
      have idF : F i = i := by simp [F,shift,show ¬i<l.length by omega,show ¬i<l.length+r.length by omega]
      change (decode B)[F i]? = ((decode D)[i]?).map _
      rw [idF,List.getElem?_eq_none (le.symm ▸ outside),List.getElem?_eq_none (ld.symm ▸ outside)]
      rfl
  · have inherited {x} (h : x ∈ decode D) : x ∈ r++l := by
      obtain ⟨i,hx⟩ := index_of_mem h
      have hi : i<d.visits.length := by
        by_cases hi : i<d.visits.length
        · exact hi
        · have stop : (decode D).length ≤ i := by omega
          rw [List.getElem?_eq_none stop] at hx
          contradiction
      rw [flip_word ha hb hc hi] at hx
      have old := List.mem_of_getElem? hx
      rw [src] at old
      exact (cut_mem (show Cut (l++r) (r++l) from ⟨l,r,rfl,rfl⟩) _).mp old
    intro x hx y hy eq
    exact (back x (inherited hx)).symm.trans ((congrArg g eq).trans (back y (inherited hy)))

#print axioms split_result
#print axioms flip_word
#print axioms carry_word
end KT84.OutputTransport
