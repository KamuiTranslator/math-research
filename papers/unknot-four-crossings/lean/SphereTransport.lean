import FaceTableMap
import LocalCarry

namespace KT84.SphereTransport
open H7.Raw H7.Raw.Local KT84.Surface KT84.Offsets KT84.CyclicPorts
open KT84.LocalInventory (Occurs)
open KT84.FaceTableMap (flat flat_map count_map)
open KamuiKnot.Sphere (FaceTable incidenceOK faceNext checkFaces)

theorem undoT (l r i : Nat) : T l r (T r l i)=i := by
  change 2*shift l r ((T r l i)/2) + (T r l i)%2 = i
  rw [half,bit,unshift]
  omega

theorem table {g e : KamuiKnot.Sphere.Diagram} (t : FaceTable) {T U : Nat → Nat}
    (old : incidenceOK g t=true) (nz : g.cw.length ≠ 0)
    (names : Occurs e) (card : e.cw.length=g.cw.length) (size : e.visits.length=2*e.cw.length)
    (inj : ∀ x y, T x=T y → x=y) (rev : ∀ p, T (U p)=p)
    (bound : ∀ p, p<4*e.cw.length → U p<4*g.cw.length) :
    incidenceOK e (t.map (List.map T))=true := by
  have nz' : e.cw.length≠0 := card.symm ▸ nz
  simp [incidenceOK,nz] at old
  have num : t.length=g.cw.length+2 := old.1.1.2
  have len : (flat t).length=4*g.cw.length := old.1.2
  have once : ∀ p, p<4*g.cw.length → segOccurrences (fun q => q==p) (flat t)=1 := old.2
  have mappedLen : (flat (t.map (List.map T))).length=4*e.cw.length := by
    rw [flat_map,List.length_map,card,len]
  have mapped : ∀ p, p<4*e.cw.length → segOccurrences (fun q => q==p) (flat (t.map (List.map T)))=1 := by
    intro p hp
    have val := (count_map T inj (flat t) (U p)).trans (once (U p) (bound p hp))
    rw [rev] at val
    simpa only [flat_map] using val
  simp only [incidenceOK,ite_eq_right nz',Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range,List.length_map]
  exact ⟨⟨⟨⟨size,KT84.FaceTableMap.allLabels names size⟩,num.trans (congrArg (·+2) card.symm)⟩,mappedLen⟩,mapped⟩

/-- On the explicit signed, locally registered domain, an actual face
    table is transported to the other representative. No validity of
    an intermediate presentation of Orbit is used. -/
theorem valid {d e : Diagram} (old : Valid d) (raw : KT84.LocalCarry.Data e) (idn : Same d e) : Valid e := by
  obtain ⟨l,r,f,g,src,dst,_,cost⟩ := KT84.Normal.same_presentation idn
  have ld : d.visits.length=l.length+r.length := by simpa [decode] using congrArg List.length src
  have le : e.visits.length=l.length+r.length := by simpa [decode,Nat.add_comm] using congrArg List.length dst
  have card : (diagram e).cw.length = (diagram d).cw.length := by simpa [diagram,crossings] using cost.symm
  obtain ⟨t,h⟩ := old.2
  have inc := (KamuiKnot.Sphere.check_sound _ _ h).1
  by_cases zero : crossings d=0
  · have n : (diagram d).cw.length=0 := by simpa [diagram,crossings] using zero
    simp [incidenceOK,n] at inc
    have empty : (diagram d).visits = [] := inc.1
    have d0 : d.visits.length=0 := by simpa [diagram] using congrArg List.length empty
    have ez : e.visits.length=0 := le.trans (ld.symm.trans d0)
    have e0 : (diagram e).visits = [] := List.length_eq_zero_iff.mp (by simpa only [diagram,List.length_map] using ez)
    exact ⟨raw.signs,[],by simp [KamuiKnot.Sphere.check,incidenceOK,card,n,e0,checkFaces]⟩
  · have vd : Valid d := old
    have sizeD := KT84.StoredFold.span vd (by omega)
    have width : 4*(diagram d).cw.length=2*(l.length+r.length) := by simp [diagram]; unfold crossings at sizeD; omega
    have n : (diagram d).cw.length≠0 := by simpa [diagram,crossings] using zero
    have size : (diagram e).visits.length=2*(diagram e).cw.length := by
      simp only [diagram,List.length_map]; unfold crossings at cost sizeD; omega
    let P := T l.length r.length
    let U := T r.length l.length
    have inj (a b : Nat) (eq : P a=P b) : a=b := KamuiKnot.Sphere.LabelRotation.dart_injective (injective _ _) eq
    have inside (p : Nat) (hp : p<4*(diagram e).cw.length) : U p<4*(diagram d).cw.length := by
      rw [card,width,Nat.add_comm l.length r.length] at hp
      rw [width,Nat.add_comm l.length r.length]
      exact bounded hp
    have incidence := table (T:=P) (U:=U) t inc n raw.inventory card size inj (undoT _ _) inside
    have reg := KT84.LocalCarry.register (KT84.LocalCarry.of_valid vd) raw src dst
    have turns (a b : Nat) (fa : faceNext (diagram d) a = some b) : faceNext (diagram e) (P a)=some (P b) := by
      have cap := KT84.UndoSwap.port_bound fa
      let A : KT84.Ports.Port d := ⟨a,cap⟩
      have mate : KT84.Reverse.J d a < 2*(diagram d).visits.length := by simpa [diagram] using KT84.Ports.j_bound A
      have rot := KT84.LocalRotation.conjugate (KT84.LocalInventory.of_valid vd) raw.inventory (injective _ _) reg mate
      rw [KT84.InverseFamily.face_rule d a cap] at fa
      rw [fa] at rot
      have moved : P a<2*e.visits.length := le.symm ▸ bounded (ld ▸ cap)
      rw [KT84.InverseFamily.face_rule e (P a) moved]
      change KamuiKnot.Sphere.LabelRotation.R (diagram e) (KT84.Reverse.J e (T l.length r.length a))=some (P b)
      rw [carry_mate ld le cap]
      exact rot
    have walks : checkFaces (faceNext (diagram d)) t=true := by
      simpa only [KamuiKnot.Sphere.check,inc,ite_true] using h
    have ok := KT84.FaceTableMap.faces turns t walks
    exact ⟨raw.signs,t.map (List.map P),by simp [KamuiKnot.Sphere.check,incidence,ok]⟩

#print axioms table
#print axioms valid
end KT84.SphereTransport
