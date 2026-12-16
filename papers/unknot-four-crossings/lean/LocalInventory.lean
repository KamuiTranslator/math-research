import StoredFold
import FaceLabels

namespace KT84.LocalInventory
open H7.Raw KT84.Surface KT84.Kernel KT84.Ports
open KamuiKnot.Sphere
open KamuiKnot.Sphere.LabelRotation (R slot unique_find inventory)

structure Occurs (g : KamuiKnot.Sphere.Diagram) : Prop where
  labels : ∀ v ∈ g.visits, 0 < v.label ∧ v.label ≤ g.cw.length
  once : ∀ v ∈ g.visits, ∀ s : Bool, segOccurrences (segVisitMatches v.label s) g.visits = 1

theorem of_valid {d : H7.Raw.Diagram} (v : Valid d) : Occurs (diagram d) := by
  obtain ⟨_,t,h⟩ := v
  have ok := (check_sound _ _ h).1
  have bounds := Inventory.certified ok
  exact ⟨bounds,fun a ha s => inventory ok (bounds a ha).1 (bounds a ha).2 s⟩

theorem append_hits {α : Type} (f : α → Bool) (a b : List α) :
    segOccurrences f (a++b) = segOccurrences f a + segOccurrences f b := by
  induction a with
  | nil => simp [segOccurrences]
  | cons x xs ih =>
    simp only [List.cons_append,segOccurrences,ih]
    split <;> omega

theorem zero_hits {α : Type} {f : α → Bool} {w : List α} (miss : ∀ a ∈ w, f a=false) :
    segOccurrences f w = 0 := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    simp [segOccurrences,miss x (by simp),ih (fun a ha => miss a (List.mem_cons_of_mem x ha))]

theorem extend (g : KamuiKnot.Sphere.Diagram) (occ : Occurs g) (s h : Bool) :
    Occurs (MarkLocal.extend g ⟨g.cw.length+1,s⟩ ⟨g.cw.length+1,!s⟩ h) := by
  let m := g.cw.length+1
  let u : KamuiKnot.Sphere.Visit := ⟨m,s⟩
  let v : KamuiKnot.Sphere.Visit := ⟨m,!s⟩
  change Occurs ⟨g.visits++[u,v],g.cw++[h]⟩
  constructor
  · intro a mem
    rcases List.mem_append.mp mem with old|added
    · obtain ⟨pos,n⟩ := occ.labels a old
      simp only [List.length_append,List.length_cons,List.length_nil]
      exact ⟨pos,by omega⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at added
      rcases added with rfl|rfl <;> simp [u,v,m]
  · intro a mem bit
    change segOccurrences (segVisitMatches a.label bit) (g.visits++[u,v])=1
    rw [append_hits]
    rcases List.mem_append.mp mem with old|added
    · have ne : a.label ≠ m := by have := (occ.labels a old).2; dsimp [m]; omega
      rw [occ.once a old bit]
      simp [segOccurrences,segVisitMatches,u,v,ne,Ne.symm ne]
    · have zero : segOccurrences (segVisitMatches m bit) g.visits=0 := by
        apply zero_hits
        intro x hx
        have ne : x.label ≠ m := by have := (occ.labels x hx).2; dsimp [m]; omega
        simp [segVisitMatches,ne,Ne.symm ne]
      simp only [List.mem_cons,List.not_mem_nil,or_false] at added
      rcases added with rfl|rfl <;> change segOccurrences (segVisitMatches m bit) g.visits + _ = 1 <;>
        rw [zero] <;> cases bit <;> cases s <;> simp [segOccurrences,segVisitMatches,u,v]

theorem mark {d : H7.Raw.Diagram} (old : Occurs (diagram d)) (p h : Bool) :
    Occurs (diagram (KT84.Peel.mark d p h)) := by
  have eq : diagram (KT84.Peel.mark d p h) = MarkLocal.extend (diagram d)
      ⟨(diagram d).cw.length+1,p⟩ ⟨(diagram d).cw.length+1,!p⟩ (decide (KT84.Peel.sign h < 0)) := by
    cases p <;> simp [KT84.Peel.mark,KT84.Peel.tag,diagram,MarkLocal.extend,crossings] <;> rfl
  rw [eq]
  exact extend _ old _ _

theorem read {g : KamuiKnot.Sphere.Diagram} (occ : Occurs g) {k o u p : Nat} {h s : Bool}
    (atP : g.visits[p/2]? = some ⟨k,s⟩) (cw : g.cw[k-1]? = some h)
    (over : g.visits[o]? = some ⟨k,true⟩) (under : g.visits[u]? = some ⟨k,false⟩) :
    R g p = slot o u h p := by
  have vo := List.mem_of_getElem? atP
  have ov := unique_find 0 (occ.once _ vo true) over
  have un := unique_find 0 (occ.once _ vo false) under
  simp [R,atP,cw,ov,un]

#print axioms of_valid
#print axioms mark
#print axioms read
end KT84.LocalInventory
