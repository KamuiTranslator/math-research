import SharedRotation
import Endpoints

namespace KT84.FaceLabels
open H7.Raw KT84.Surface KT84.Kernel KT84.Ports KT84.UndoSwap KT84.InverseFamily
open KamuiKnot.Sphere.LabelRotation (R slot read_R inventory hits_witness)

def label (d : Diagram) (i : Nat) := (get d i).natAbs

theorem label_at {d : Diagram} {i : Nat} {v : KamuiKnot.Sphere.Visit}
    (hit : (diagram d).visits[i]? = some v) : label d i = v.label := by
  simp only [diagram,List.getElem?_map] at hit
  cases eq : d.visits[i]? with
  | none => simp [eq] at hit
  | some z =>
    have vz : (⟨z.natAbs,decide (0<z)⟩ : KamuiKnot.Sphere.Visit) = v := by simpa [eq] using hit
    simpa [label,KT84.Kernel.get,eq] using congrArg KamuiKnot.Sphere.Visit.label vz

theorem slot_pairs {o u p q : Nat} {h : Bool} (step : slot o u h p = some q) :
    (p/2=o ∧ q/2=u) ∨ (p/2=u ∧ q/2=o) := by
  cases h <;> simp only [slot,Bool.false_eq_true,ite_false,ite_true,segRotate] at step <;>
    (repeat' split at step) <;> simp_all <;> omega

/-- Across an actual face corner the incoming mate and outgoing dart
    are at the two different visits of the same crossing. -/
theorem corner {d : Diagram} (vd : Valid d) {p q : Nat}
    (step : KamuiKnot.Sphere.faceNext (diagram d) p = some q) :
    label d (KT84.Reverse.J d p / 2) = label d (q/2) ∧ KT84.Reverse.J d p / 2 ≠ q/2 := by
  obtain ⟨_,table,ht⟩ := vd
  have valid := (KamuiKnot.Sphere.check_sound _ _ ht).1
  have cap := port_bound step
  let P : Port d := ⟨p,cap⟩
  let k := KT84.Reverse.J d p
  have bound : k < 2*(diagram d).visits.length := by simpa [diagram,k] using j_bound P
  have idx : k/2 < (diagram d).visits.length := by omega
  let v := (diagram d).visits[k/2]'idx
  have atK : (diagram d).visits[k/2]? = some v := List.getElem?_eq_getElem idx
  have vr := KamuiKnot.Sphere.Inventory.certified valid _ (List.mem_of_getElem? atK)
  have cwidx : v.label-1 < (diagram d).cw.length := by omega
  have cw : (diagram d).cw[v.label-1]? = some (diagram d).cw[v.label-1] := List.getElem?_eq_getElem cwidx
  have up := inventory valid vr.1 vr.2 true
  have dn := inventory valid vr.1 vr.2 false
  obtain ⟨o,atO⟩ := hits_witness (by omega : 0 < segOccurrences (segVisitMatches v.label true) (diagram d).visits)
  obtain ⟨u,atU⟩ := hits_witness (by omega : 0 < segOccurrences (segVisitMatches v.label false) (diagram d).visits)
  have different : o ≠ u := by
    rintro rfl
    rw [atO] at atU
    exact Bool.noConfusion (congrArg KamuiKnot.Sphere.Visit.over (Option.some.inj atU))
  rw [face_rule d p cap] at step
  change R (diagram d) k = some q at step
  rw [read_R (p := k) valid vr.1 vr.2 atK cw atO atU] at step
  change label d (k/2) = label d (q/2) ∧ k/2 ≠ q/2
  rcases slot_pairs step with ⟨i,j⟩|⟨i,j⟩
  · exact ⟨(label_at atK).trans (j.symm ▸ (label_at atU).symm),by omega⟩
  · exact ⟨(label_at atK).trans (j.symm ▸ (label_at atO).symm),by omega⟩

def endpoints (d : Diagram) (p : Nat) :=
  (label d (edgeAt d.visits.length p), label d (after d (edgeAt d.visits.length p)))

def pair (s : Nat × Nat) (a b : Nat) := (s.1=a ∧ s.2=b) ∨ (s.1=b ∧ s.2=a)

theorem edge_pair {d : Diagram} (v : Valid d) {p q : Nat}
    (h : KamuiKnot.Sphere.faceNext (diagram d) p = some q) :
    pair (endpoints d p) (label d (p/2)) (label d (q/2)) := by
  let P : Port d := ⟨p,port_bound h⟩
  have he : label d ((j P).val/2) = label d (q/2) := (corner v h).1
  rcases KT84.Endpoints.at_ends P with ⟨a,b⟩|⟨a,b⟩
  · exact .inl ⟨congrArg (label d) a.symm,(congrArg (label d) b.symm).trans he⟩
  · exact .inr ⟨(congrArg (label d) a.symm).trans he,congrArg (label d) b.symm⟩

theorem triangle_edges {d : Diagram} (v : Valid d) {p q r : Nat} (ok : triangle d p q r = true) :
    ∃ a b c : Nat, [a,b,c].Nodup ∧ pair (endpoints d p) a b ∧
      pair (endpoints d q) b c ∧ pair (endpoints d r) c a := by
  simp only [triangle,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨h,dist⟩, _⟩, _⟩ := ok
  exact ⟨_,_,_,dist.2,edge_pair v h.1,edge_pair v h.2.1,edge_pair v h.2.2⟩

/-- In particular no edge of a recognized triangle can be the
    internal edge of a marked type I monogon. -/
theorem no_loop_edge {d : Diagram} (v : Valid d) {p q r : Nat} (ok : triangle d p q r = true)
    {t : Nat} (used : t ∈ [p,q,r]) : (endpoints d t).1 ≠ (endpoints d t).2 := by
  obtain ⟨a,b,c,dist,x,y,z⟩ := triangle_edges v ok
  simp at dist used
  unfold pair at x y z
  grind

#print axioms corner
#print axioms triangle_edges
#print axioms no_loop_edge
end KT84.FaceLabels
