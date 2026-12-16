import Bypass
import SphereTransport
import CutMark

/- The converse of adding a curl: a valid diagram that ends with a curl
   stays valid when the curl is taken away. -/
namespace KT84.Uncurl
open H7.Raw H7.Raw.Local KT84.Surface
open KT84.Peel (mark labelsOK sign)
open KT84.LocalInventory (Occurs append_hits)
open KT84.FaceTableMap (flat)
open KT84.Bypass (Skip keep old)
open KamuiKnot.Sphere (faceNext incidenceOK checkFaces FaceTable)
open KamuiKnot.Sphere.LabelRotation (R slot unique_find hits_witness Register)
open KT84.Reverse (J)

theorem slot_t {o u p q : Nat} (ne : o≠u) (key : (p=2*o ∧ q=2*u) ∨ (p=2*u ∧ q=2*o+1) ∨
    (p=2*o+1 ∧ q=2*u+1) ∨ (p=2*u+1 ∧ q=2*o)) : slot o u true p=some q := by
  simp only [slot,segRotate,ite_true]
  repeat' split
  all_goals first | exact congrArg some (by omega) | (exfalso; omega)

theorem slot_f {o u p q : Nat} (ne : o≠u) (key : (p=2*o ∧ q=2*u+1) ∨ (p=2*u+1 ∧ q=2*o+1) ∨
    (p=2*o+1 ∧ q=2*u) ∨ (p=2*u ∧ q=2*o)) : slot o u false p=some q := by
  simp only [slot,segRotate,Bool.false_eq_true,ite_false]
  repeat' split
  all_goals first | exact congrArg some (by omega) | (exfalso; omega)

theorem index_lt {α : Type} {w : List α} {i : Nat} {v : α} (h : w[i]?=some v) : i<w.length := by
  by_cases c : i<w.length
  · exact c
  · rw [List.getElem?_eq_none (by omega)] at h
    cases h

/-- Around each crossing every dart has a next dart, inside the record. -/
theorem turn {g : KamuiKnot.Sphere.Diagram} (occ : Occurs g) {p : Nat} (cap : p<2*g.visits.length) :
    ∃ q, q<2*g.visits.length ∧ R g p=some q := by
  have idx : p/2<g.visits.length := by omega
  obtain ⟨⟨k,s⟩,here⟩ : ∃ v, g.visits[p/2]?=some v := ⟨_,List.getElem?_eq_getElem idx⟩
  have mem := List.mem_of_getElem? here
  have size := occ.labels _ mem
  have up := occ.once _ mem true
  have dn := occ.once _ mem false
  change 0<k ∧ k≤g.cw.length at size
  change segOccurrences (segVisitMatches k true) g.visits=1 at up
  change segOccurrences (segVisitMatches k false) g.visits=1 at dn
  have cwidx : k-1<g.cw.length := by omega
  have cw : g.cw[k-1]?=some g.cw[k-1] := List.getElem?_eq_getElem cwidx
  obtain ⟨o,atO⟩ := hits_witness (by omega : 0<segOccurrences (segVisitMatches k true) g.visits)
  obtain ⟨u,atU⟩ := hits_witness (by omega : 0<segOccurrences (segVisitMatches k false) g.visits)
  have capO := index_lt atO
  have capU := index_lt atU
  have ne : o≠u := by
    intro e
    rw [e] at atO
    have same := Option.some.inj (atO.symm.trans atU)
    have bits : true=false := congrArg KamuiKnot.Sphere.Visit.over same
    cases bits
  have place : p/2=o ∨ p/2=u := by
    cases s with
    | true =>
      have e := (unique_find 0 up here).symm.trans (unique_find 0 up atO)
      have e' := Option.some.inj e
      exact .inl (by omega)
    | false =>
      have e := (unique_find 0 dn here).symm.trans (unique_find 0 dn atU)
      have e' := Option.some.inj e
      exact .inr (by omega)
  rw [KT84.LocalInventory.read occ here cw atO atU]
  have parity : p%2=0 ∨ p%2=1 := by omega
  cases g.cw[k-1] with
  | true =>
    rcases place with e|e <;> rcases parity with b|b
    · exact ⟨2*u,by omega,slot_t ne (by omega)⟩
    · exact ⟨2*u+1,by omega,slot_t ne (by omega)⟩
    · exact ⟨2*o+1,by omega,slot_t ne (by omega)⟩
    · exact ⟨2*o,by omega,slot_t ne (by omega)⟩
  | false =>
    rcases place with e|e <;> rcases parity with b|b
    · exact ⟨2*u+1,by omega,slot_f ne (by omega)⟩
    · exact ⟨2*u,by omega,slot_f ne (by omega)⟩
    · exact ⟨2*o,by omega,slot_f ne (by omega)⟩
    · exact ⟨2*o+1,by omega,slot_f ne (by omega)⟩

theorem shape (d : Diagram) (s h : Bool) : diagram (mark d s h)=
    ⟨(diagram d).visits++[⟨crossings d+1,s⟩,⟨crossings d+1,!s⟩],(diagram d).cw++[decide (sign h<0)]⟩ := by
  cases s <;> simp [mark,KT84.Peel.tag,diagram,crossings] <;> omega

theorem inner {d : Diagram} {s h : Bool} (occ : Occurs (diagram (mark d s h))) (lab : labelsOK d) :
    Occurs (diagram d) := by
  have bound : ∀ v∈(diagram d).visits, 0<v.label ∧ v.label≤crossings d := by
    intro v hv
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hv
    exact lab z hz
  have card : (diagram d).cw.length=crossings d := by simp [diagram,crossings]
  constructor
  · intro v hv
    rw [card]
    exact bound v hv
  · intro v hv b
    have big : v∈(diagram (mark d s h)).visits := by
      rw [shape]
      exact List.mem_append.mpr (.inl hv)
    have one := occ.once v big b
    rw [shape] at one
    change segOccurrences (segVisitMatches v.label b)
      ((diagram d).visits++[⟨crossings d+1,s⟩,⟨crossings d+1,!s⟩])=1 at one
    rw [append_hits] at one
    have none : segOccurrences (segVisitMatches v.label b)
        ([⟨crossings d+1,s⟩,⟨crossings d+1,!s⟩] : List KamuiKnot.Sphere.Visit)=0 := by
      have small := (bound v hv).2
      have ne : crossings d+1≠v.label := by omega
      simp [segOccurrences,segVisitMatches,ne]
    omega

/-- Away from the curl the rotation is the one of the smaller record. -/
theorem rotation {d : Diagram} {s h : Bool} (occ : Occurs (diagram (mark d s h))) (lab : labelsOK d)
    {p : Nat} (cap : p<2*(diagram d).visits.length) :
    R (diagram (mark d s h)) p=R (diagram d) p := by
  have reg : Register (diagram d) (diagram (mark d s h)) (fun i => i) (fun i => i) := by
    constructor
    · intro i v hit
      have small := index_lt hit
      rw [shape]
      change ((diagram d).visits++_)[i]?=some v
      rw [List.getElem?_append_left small]
      exact hit
    · intro i v b _ hit
      have small := index_lt hit
      rw [shape]
      change ((diagram d).cw++_)[v.label-1]?=some b
      rw [List.getElem?_append_left small]
      exact hit
  have same : ∀ x, KamuiKnot.Sphere.LabelRotation.dartMap (fun i => i) x=x := by
    intro x
    change 2*(x/2)+x%2=x
    omega
  have rot := KT84.LocalRotation.conjugate (inner occ lab) occ (fun _ _ e => e) reg cap
  rw [same] at rot
  rw [rot]
  cases R (diagram d) p with
  | none => rfl
  | some q => exact congrArg some (same q)

/-- The four new darts. Either the second or the third is a face by itself. -/
theorem corners {d : Diagram} {s h : Bool} (occ : Occurs (diagram (mark d s h))) {L : Nat}
    (len : d.visits.length=L) :
    (R (diagram (mark d s h)) (2*L)=some (2*L+2) ∧ R (diagram (mark d s h)) (2*L+2)=some (2*L+1) ∧
      R (diagram (mark d s h)) (2*L+1)=some (2*L+3) ∧ R (diagram (mark d s h)) (2*L+3)=some (2*L)) ∨
    (R (diagram (mark d s h)) (2*L)=some (2*L+3) ∧ R (diagram (mark d s h)) (2*L+3)=some (2*L+1) ∧
      R (diagram (mark d s h)) (2*L+1)=some (2*L+2) ∧ R (diagram (mark d s h)) (2*L+2)=some (2*L)) := by
  have long : (diagram d).visits.length=L := by simpa [diagram] using len
  have card : (diagram d).cw.length=crossings d := by simp [diagram,crossings]
  have first : (diagram (mark d s h)).visits[L]?=some ⟨crossings d+1,s⟩ := by
    rw [shape]
    change ((diagram d).visits++_)[L]?=_
    rw [List.getElem?_append_right (by omega),long,Nat.sub_self]
    rfl
  have second : (diagram (mark d s h)).visits[L+1]?=some ⟨crossings d+1,!s⟩ := by
    rw [shape]
    change ((diagram d).visits++_)[L+1]?=_
    rw [List.getElem?_append_right (by omega),long,Nat.add_sub_cancel_left]
    rfl
  obtain ⟨b,cw⟩ : ∃ b, (diagram (mark d s h)).cw[crossings d+1-1]?=some b := by
    refine ⟨decide (sign h<0),?_⟩
    rw [shape]
    change ((diagram d).cw++_)[crossings d+1-1]?=_
    rw [Nat.add_sub_cancel,List.getElem?_append_right (by omega),card,Nat.sub_self]
    rfl
  have i0 : (2*L)/2=L := by omega
  have i1 : (2*L+1)/2=L := by omega
  have i2 : (2*L+2)/2=L+1 := by omega
  have i3 : (2*L+3)/2=L+1 := by omega
  cases s with
  | true =>
    have second' : (diagram (mark d true h)).visits[L+1]?=some ⟨crossings d+1,false⟩ := second
    have r0 := KT84.LocalInventory.read (p:=2*L) occ (by rw [i0]; exact first) cw first second'
    have r1 := KT84.LocalInventory.read (p:=2*L+1) occ (by rw [i1]; exact first) cw first second'
    have r2 := KT84.LocalInventory.read (p:=2*L+2) occ (by rw [i2]; exact second') cw first second'
    have r3 := KT84.LocalInventory.read (p:=2*L+3) occ (by rw [i3]; exact second') cw first second'
    have ne : L≠L+1 := by omega
    cases b with
    | true =>
      exact .inl ⟨r0.trans (slot_t ne (by omega)),r2.trans (slot_t ne (by omega)),
        r1.trans (slot_t ne (by omega)),r3.trans (slot_t ne (by omega))⟩
    | false =>
      exact .inr ⟨r0.trans (slot_f ne (by omega)),r3.trans (slot_f ne (by omega)),
        r1.trans (slot_f ne (by omega)),r2.trans (slot_f ne (by omega))⟩
  | false =>
    have second' : (diagram (mark d false h)).visits[L+1]?=some ⟨crossings d+1,true⟩ := second
    have r0 := KT84.LocalInventory.read (p:=2*L) occ (by rw [i0]; exact first) cw second' first
    have r1 := KT84.LocalInventory.read (p:=2*L+1) occ (by rw [i1]; exact first) cw second' first
    have r2 := KT84.LocalInventory.read (p:=2*L+2) occ (by rw [i2]; exact second') cw second' first
    have r3 := KT84.LocalInventory.read (p:=2*L+3) occ (by rw [i3]; exact second') cw second' first
    have ne : L+1≠L := by omega
    cases b with
    | true =>
      exact .inr ⟨r0.trans (slot_t ne (by omega)),r3.trans (slot_t ne (by omega)),
        r1.trans (slot_t ne (by omega)),r2.trans (slot_t ne (by omega))⟩
    | false =>
      exact .inl ⟨r0.trans (slot_f ne (by omega)),r2.trans (slot_f ne (by omega)),
        r1.trans (slot_f ne (by omega)),r3.trans (slot_f ne (by omega))⟩

theorem mate_first (d : Diagram) (pos : 0<d.visits.length) : J d 0=2*d.visits.length-1 := by
  unfold J
  simp only [show ¬0%2=1 by omega,ite_false]
  rw [Nat.zero_add,Nat.mod_eq_of_lt (by omega)]

theorem mate_last (d : Diagram) (pos : 0<d.visits.length) : J d (2*d.visits.length-1)=0 := by
  unfold J
  have odd : (2*d.visits.length-1)%2=1 := by omega
  have all : 2*d.visits.length-1+1=2*d.visits.length := by omega
  simp only [odd,ite_true]
  rw [all,Nat.mod_self]

theorem mate_odd (d : Diagram) {p : Nat} (odd : p%2=1) (cap : p+1<2*d.visits.length) : J d p=p+1 := by
  unfold J
  simp only [odd,ite_true]
  exact Nat.mod_eq_of_lt cap

theorem mate_even (d : Diagram) {p : Nat} (even : p%2=0) (pos : 0<p) (cap : p<2*d.visits.length) :
    J d p=p-1 := by
  unfold J
  have e : p+2*d.visits.length-1=p-1+2*d.visits.length := by omega
  simp only [show ¬p%2=1 by omega,ite_false]
  rw [e,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

/-- First dart of the smaller record met on the way through the curl. -/
def go (d : Diagram) (N x : Nat) : Option Nat :=
  if x<N then some x else if x=N ∨ x=N+1 then R (diagram d) (N-1) else R (diagram d) 0

theorem go_old {d : Diagram} {N x : Nat} (h : x<N) : go d N x=some x := if_pos h
theorem go_front {d : Diagram} {N x : Nat} (h : x=N ∨ x=N+1) : go d N x=R (diagram d) (N-1) := by
  unfold go
  rw [if_neg (by omega),if_pos h]
theorem go_back {d : Diagram} {N x : Nat} (h : x=N+2 ∨ x=N+3) : go d N x=R (diagram d) 0 := by
  unfold go
  rw [if_neg (by omega),if_neg (by omega)]

theorem skips {d : Diagram} {s h : Bool} (occ : Occurs (diagram (mark d s h))) (lab : labelsOK d)
    (pos : 0<crossings d) (wide : 0<d.visits.length) :
    ∃ m, m<2*d.visits.length+4 ∧ Skip (2*d.visits.length) m (faceNext (diagram (mark d s h)))
      (faceNext (diagram d)) (go d (2*d.visits.length)) := by
  obtain ⟨L,len⟩ : ∃ L, d.visits.length=L := ⟨_,rfl⟩
  have long : (mark d s h).visits.length=L+2 := by simp [mark,len]
  have small : (diagram d).visits.length=L := by simpa [diagram] using len
  have low := inner occ lab
  have G (p : Nat) (cap : p<2*(L+2)) :
      faceNext (diagram (mark d s h)) p=R (diagram (mark d s h)) (J (mark d s h) p) :=
    KT84.InverseFamily.face_rule _ _ (by omega)
  have g (p : Nat) (cap : p<2*L) : faceNext (diagram d) p=R (diagram d) (J d p) :=
    KT84.InverseFamily.face_rule _ _ (by omega)
  have g0 : faceNext (diagram d) 0=R (diagram d) (2*L-1) := by
    rw [g 0 (by omega),mate_first d wide,len]
  have gl : faceNext (diagram d) (2*L-1)=R (diagram d) 0 := by
    have m := mate_last d wide
    rw [len] at m
    rw [g (2*L-1) (by omega),m]
  have G0 : faceNext (diagram (mark d s h)) 0=R (diagram (mark d s h)) (2*L+3) := by
    have m := mate_first (mark d s h) (by omega)
    rw [long] at m
    rw [G 0 (by omega),m,show 2*(L+2)-1=2*L+3 by omega]
  have Gl : faceNext (diagram (mark d s h)) (2*L-1)=R (diagram (mark d s h)) (2*L) := by
    rw [G (2*L-1) (by omega),mate_odd _ (by omega) (by omega),show 2*L-1+1=2*L by omega]
  have rot {p : Nat} (cap : p<2*L) : R (diagram (mark d s h)) p=R (diagram d) p :=
    rotation occ lab (by omega)
  have n0 : faceNext (diagram (mark d s h)) (2*L)=R (diagram d) (2*L-1) := by
    rw [G (2*L) (by omega),mate_even _ (by omega) (by omega) (by omega),rot (by omega)]
  have n1 : faceNext (diagram (mark d s h)) (2*L+1)=R (diagram (mark d s h)) (2*L+2) := by
    rw [G (2*L+1) (by omega),mate_odd _ (by omega) (by omega)]
  have n2 : faceNext (diagram (mark d s h)) (2*L+2)=R (diagram (mark d s h)) (2*L+1) := by
    rw [G (2*L+2) (by omega),mate_even _ (by omega) (by omega) (by omega),show 2*L+2-1=2*L+1 by omega]
  have n3 : faceNext (diagram (mark d s h)) (2*L+3)=R (diagram d) 0 := by
    have m := mate_last (mark d s h) (by omega)
    rw [long,show 2*(L+2)-1=2*L+3 by omega] at m
    rw [G (2*L+3) (by omega),m,rot (by omega)]
  obtain ⟨a,capA,ha⟩ := turn low (p:=2*L-1) (by omega)
  obtain ⟨b,capB,hb⟩ := turn low (p:=0) (by omega)
  rw [small] at capA capB
  have middle {x y : Nat} (px : 0<x) (cx : x+1<2*L) (e : faceNext (diagram (mark d s h)) x=some y) :
      faceNext (diagram d) x=go d (2*L) y := by
    have inside : KT84.ProjectIII.Interior d x := ⟨px,by omega⟩
    rw [KT84.ProjectIII.face_mark inside s h lab pos] at e
    have mate : J d x<2*(diagram d).visits.length := by
      rw [small]
      rcases (by omega : x%2=0 ∨ x%2=1) with even|odd
      · rw [mate_even d even px (by omega)]
        omega
      · rw [mate_odd d odd (by omega)]
        omega
    obtain ⟨q,capQ,hq⟩ := turn low mate
    have same : q=y := by
      have t := e
      rw [g x (by omega),hq] at t
      exact Option.some.inj t
    rw [e,go_old (by omega)]
  have top {x y : Nat} (big : ¬x<2*L) (e : faceNext (diagram (mark d s h)) x=some y) :
      x=2*L ∨ x=2*L+1 ∨ x=2*L+2 ∨ x=2*L+3 := by
    have cap := KT84.UndoSwap.port_bound e
    omega
  rw [len]
  rcases corners occ len with ⟨c0,c2,c1,c3⟩|⟨c0,c3,c1,c2⟩
  · rw [c3] at G0
    rw [c0] at Gl
    rw [c2] at n1
    rw [c1] at n2
    refine ⟨2*L+1,by omega,⟨fun x hx => go_old hx,?_,?_,n1,by omega,?_⟩⟩
    · intro x y hx e
      by_cases z : x=0
      · rw [z,G0] at e
        have v := Option.some.inj e
        rw [z,g0,go_front (by omega)]
      · by_cases t : x=2*L-1
        · rw [t,Gl] at e
          have v := Option.some.inj e
          rw [t,gl,go_back (by omega)]
        · exact middle (by omega) (by omega) e
    · intro x y hx e
      rcases top hx e with t|t|t|t
      · rw [t,n0,ha] at e
        have v := Option.some.inj e
        rw [go_front (by omega),ha,go_old (by omega),v]
      · rw [t,n1] at e
        have v := Option.some.inj e
        rw [go_front (by omega),go_front (by omega)]
      · rw [t,n2] at e
        have v := Option.some.inj e
        rw [go_back (by omega),go_back (by omega)]
      · rw [t,n3,hb] at e
        have v := Option.some.inj e
        rw [go_back (by omega),hb,go_old (by omega),v]
    · intro x y hx ne e
      rcases top hx e with t|t|t|t
      · rw [t,n0,ha] at e
        have v := Option.some.inj e
        exact .inl (by omega)
      · exact (ne t).elim
      · rw [t,n2] at e
        have v := Option.some.inj e
        exact .inr ⟨b,by rw [← v,n3,hb],capB⟩
      · rw [t,n3,hb] at e
        have v := Option.some.inj e
        exact .inl (by omega)
  · rw [c3] at G0
    rw [c0] at Gl
    rw [c2] at n1
    rw [c1] at n2
    refine ⟨2*L+2,by omega,⟨fun x hx => go_old hx,?_,?_,n2,by omega,?_⟩⟩
    · intro x y hx e
      by_cases z : x=0
      · rw [z,G0] at e
        have v := Option.some.inj e
        rw [z,g0,go_front (by omega)]
      · by_cases t : x=2*L-1
        · rw [t,Gl] at e
          have v := Option.some.inj e
          rw [t,gl,go_back (by omega)]
        · exact middle (by omega) (by omega) e
    · intro x y hx e
      rcases top hx e with t|t|t|t
      · rw [t,n0,ha] at e
        have v := Option.some.inj e
        rw [go_front (by omega),ha,go_old (by omega),v]
      · rw [t,n1] at e
        have v := Option.some.inj e
        rw [go_front (by omega),go_front (by omega)]
      · rw [t,n2] at e
        have v := Option.some.inj e
        rw [go_back (by omega),go_back (by omega)]
      · rw [t,n3,hb] at e
        have v := Option.some.inj e
        rw [go_back (by omega),hb,go_old (by omega),v]
    · intro x y hx ne e
      rcases top hx e with t|t|t|t
      · rw [t,n0,ha] at e
        have v := Option.some.inj e
        exact .inl (by omega)
      · rw [t,n1] at e
        have v := Option.some.inj e
        exact .inr ⟨a,by rw [← v,n0,ha],capA⟩
      · exact (ne t).elim
      · rw [t,n3,hb] at e
        have v := Option.some.inj e
        exact .inl (by omega)

theorem parts {e : KamuiKnot.Sphere.Diagram} {t : FaceTable} (nz : e.cw.length≠0)
    (inc : incidenceOK e t=true) : t.length=e.cw.length+2 ∧
      ∀ p, p<4*e.cw.length → segOccurrences (fun q => q==p) (flat t)=1 := by
  simp [incidenceOK,nz] at inc
  exact ⟨inc.1.1.2,inc.2⟩

theorem build {e : KamuiKnot.Sphere.Diagram} {t : FaceTable} (nz : e.cw.length≠0) (names : Occurs e)
    (size : e.visits.length=2*e.cw.length) (num : t.length=e.cw.length+2)
    (len : (flat t).length=4*e.cw.length)
    (once : ∀ p, p<4*e.cw.length → segOccurrences (fun q => q==p) (flat t)=1) : incidenceOK e t=true := by
  simp only [incidenceOK,if_neg nz,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range]
  exact ⟨⟨⟨⟨size,KT84.FaceTableMap.allLabels names size⟩,num⟩,len⟩,once⟩

/-- Taking the final curl away keeps the sphere check. -/
theorem valid {d : Diagram} {s h : Bool} (v : Valid (mark d s h)) (lab : labelsOK d)
    (pos : 0<crossings d) : Valid d := by
  have more : crossings (mark d s h)=crossings d+1 := by simp [mark,crossings]
  have span := KT84.StoredFold.span v (by omega)
  have long : (mark d s h).visits.length=d.visits.length+2 := by simp [mark]
  have size : d.visits.length=2*crossings d := by omega
  have occ := KT84.LocalInventory.of_valid v
  have low := inner occ lab
  have signs : validSigns d=true := by
    unfold validSigns
    apply List.all_eq_true.mpr
    intro z hz
    have big : z∈(mark d s h).hands := by
      change z∈d.hands++[sign h]
      exact List.mem_append.mpr (.inl hz)
    exact List.all_eq_true.mp v.1 z big
  have card : (diagram d).cw.length=crossings d := by simp [diagram,crossings]
  have card' : (diagram (mark d s h)).cw.length=crossings d+1 := by
    have q : (diagram (mark d s h)).cw.length=crossings (mark d s h) := by simp [diagram,crossings]
    exact q.trans more
  have wide : (diagram d).visits.length=2*(diagram d).cw.length := by
    rw [card]
    simpa [diagram] using size
  obtain ⟨_,t,ok⟩ := v
  have inc := (KamuiKnot.Sphere.check_sound _ _ ok).1
  have walks : checkFaces (faceNext (diagram (mark d s h))) t=true := by
    simpa only [KamuiKnot.Sphere.check,inc,ite_true] using ok
  obtain ⟨num,once⟩ := parts (by omega) inc
  rw [card'] at num once
  obtain ⟨m,capM,k⟩ := skips occ lab pos (by omega)
  obtain ⟨good,e,count,le,least⟩ := KT84.Bypass.faces k t walks
  have single := once m (by omega)
  have e1 : e=1 := by
    have l := least (by omega)
    omega
  have again : incidenceOK (diagram d) (keep (2*d.visits.length) t)=true := by
    apply build (by omega) low wide
    · rw [card]
      omega
    · rw [KT84.Bypass.keep_flat,KT84.Bypass.width,
        KT84.Bypass.below (flat t) (2*d.visits.length) (fun p hp => once p (by omega)),card]
      omega
    · intro p hp
      rw [card] at hp
      rw [KT84.Bypass.keep_flat,KT84.Bypass.count_keep (by omega)]
      exact once p (by omega)
  exact ⟨signs,keep (2*d.visits.length) t,by simp [KamuiKnot.Sphere.check,again,good]⟩

#print axioms turn
#print axioms rotation
#print axioms corners
#print axioms skips
#print axioms valid
end KT84.Uncurl
