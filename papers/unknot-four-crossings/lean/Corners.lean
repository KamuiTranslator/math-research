import LocalCarry
import ShadowEdges

namespace KT84.Corners
open H7.Raw H7.Raw.Local KT84.Surface KT84.Kernel KT84.Ports KT84.InverseFamily KT84.StartDown
open KT84.UndoSwap (port_bound edge_bound)
open KT84.ShadowEdges (arc actual_arc)
open KT84.FaceLabels (slot_pairs)
open KT84.TriangleCarry (readVisit decoded)
open KamuiKnot.Sphere.LabelRotation (R slot hits_witness)

/-- The visit reached by a dart on its traversal edge. Odd darts leave the
    tail of the edge, even darts leave its head. -/
def arrive (s : Bool) (e : Arc) : Visit := if s then e.2 else e.1
def leave (t : Bool) (f : Arc) : Visit := if t then f.1 else f.2

/-- One clockwise face corner, read only from two directed word edges. -/
def corner (s : Bool) (e : Arc) (t : Bool) (f : Arc) : Bool :=
  decide ((leave t f).name=(arrive s e).name ∧ (leave t f).over=(!(arrive s e).over) ∧
    t=Bool.xor (Bool.xor (!s) (arrive s e).hand) (!(arrive s e).over))

def high (e : Arc) : Bool := e.1.over && e.2.over

theorem slot_turn {o u k q : Nat} {hand over : Bool} (ne : o≠u)
    (here : k/2=if over then o else u) (step : slot o u (!hand) k=some q) :
    q/2=(if over then u else o) ∧ q%2=(if hand=over then 1-k%2 else k%2) := by
  cases hand <;> cases over <;>
    simp only [slot,segRotate,Bool.not_true,Bool.not_false,Bool.false_eq_true,reduceCtorEq,
      ite_true,ite_false] at step here ⊢ <;>
    (repeat' split at step) <;>
    first
    | contradiction
    | (have val := Option.some.inj step; omega)
    | (simp at step; omega)

theorem arrival {d : Diagram} (p : Port d) :
    (j p).val/2=if p.val%2=1 then after d (edgeAt d.visits.length p.val) else edgeAt d.visits.length p.val := by
  unfold after
  rw [KT84.Endpoints.succ_formula (edge_bound p.isLt),edge_formula p.isLt]
  change KT84.Reverse.J d p.val/2=_
  rw [j_formula]
  have h := p.isLt
  unfold edgeIndex adjacent
  repeat' split
  all_goals omega

theorem departure {d : Diagram} (p : Port d) :
    p.val/2=if p.val%2=1 then edgeAt d.visits.length p.val else after d (edgeAt d.visits.length p.val) := by
  unfold after
  rw [KT84.Endpoints.succ_formula (edge_bound p.isLt),edge_formula p.isLt]
  have h := p.isLt
  unfold edgeIndex
  repeat' split
  all_goals omega

theorem arrives {d : Diagram} (p : Port d) :
    arrive (decide (p.val%2=1)) (arc d p.val)=readVisit d ((j p).val/2) := by
  by_cases z : p.val%2=1
  · have i := (arrival p).trans (if_pos z)
    rw [decide_eq_true z,i] <;> rfl
  · have i := (arrival p).trans (if_neg z)
    rw [decide_eq_false z,i] <;> rfl

theorem leaves {d : Diagram} (p : Port d) :
    leave (decide (p.val%2=1)) (arc d p.val)=readVisit d (p.val/2) := by
  by_cases z : p.val%2=1
  · have i := (departure p).trans (if_pos z)
    rw [decide_eq_true z,i] <;> rfl
  · have i := (departure p).trans (if_neg z)
    rw [decide_eq_false z,i] <;> rfl

theorem bit_rule {p k q : Nat} {hand over : Bool} (mate : k%2=1-p%2)
    (bit : q%2=(if hand=over then 1-k%2 else k%2)) :
    decide (q%2=1)=Bool.xor (Bool.xor (!decide (p%2=1)) hand) (!over) := by
  rw [mate] at bit
  have parity : p%2=0 ∨ p%2=1 := by omega
  rcases parity with z|z <;> rw [z] at bit ⊢ <;> cases hand <;> cases over <;> rw [bit] <;> rfl

/-- Every face step of a diagram with complete incidence obeys the
    word-level corner rule. No face table or sphericity is used here. -/
theorem turn {d : Diagram} (raw : KT84.LocalCarry.Data d) {p q : Nat}
    (step : KamuiKnot.Sphere.faceNext (diagram d) p=some q) :
    corner (decide (p%2=1)) (arc d p) (decide (q%2=1)) (arc d q)=true := by
  have cap := port_bound step
  obtain ⟨k,kdef⟩ : ∃ k : Nat, k=KT84.Reverse.J d p := ⟨_,rfl⟩
  have kcap : k<2*d.visits.length := by rw [kdef]; exact j_bound (⟨p,cap⟩ : Port d)
  have mate : k%2=1-p%2 := by rw [kdef]; exact KT84.Endpoints.j_bit (⟨p,cap⟩ : Port d)
  have idx : k/2<d.visits.length := by omega
  obtain ⟨x,xdef⟩ : ∃ x : Visit, x=readVisit d (k/2) := ⟨_,rfl⟩
  have atW : (decode d)[k/2]?=some x := by rw [xdef]; exact decoded idx
  have atK : (diagram d).visits[k/2]?=some ⟨x.name,x.over⟩ := by
    rw [KT84.WordTransport.visits,List.getElem?_map,atW] <;> rfl
  have cw := KT84.LocalCarry.hand raw (List.mem_of_getElem? atW)
  have known := List.mem_of_getElem? atK
  have up : segOccurrences (segVisitMatches x.name true) (diagram d).visits=1 :=
    raw.inventory.once _ known true
  have dn : segOccurrences (segVisitMatches x.name false) (diagram d).visits=1 :=
    raw.inventory.once _ known false
  obtain ⟨o,atO⟩ := hits_witness (by omega : 0<segOccurrences (segVisitMatches x.name true) (diagram d).visits)
  obtain ⟨u,atU⟩ := hits_witness (by omega : 0<segOccurrences (segVisitMatches x.name false) (diagram d).visits)
  have different : o≠u := by
    rintro rfl
    rw [atO] at atU
    exact Bool.noConfusion (congrArg KamuiKnot.Sphere.Visit.over (Option.some.inj atU))
  rw [face_rule d p cap,← kdef,KT84.LocalInventory.read (p:=k) raw.inventory atK cw atO atU] at step
  have here : k/2=if x.over then o else u := by
    rcases slot_pairs step with ⟨i,_⟩|⟨i,_⟩
    · have bit : x.over=true := by
        rw [i,atO] at atK
        exact (congrArg KamuiKnot.Sphere.Visit.over (Option.some.inj atK)).symm
      exact i.trans (if_pos bit).symm
    · have bit : x.over=false := by
        rw [i,atU] at atK
        exact (congrArg KamuiKnot.Sphere.Visit.over (Option.some.inj atK)).symm
      exact i.trans (if_neg (by rw [bit]; exact Bool.false_ne_true)).symm
  obtain ⟨half,bit⟩ := slot_turn different here step
  have atQ : (diagram d).visits[q/2]?=some ⟨x.name,!x.over⟩ := by
    rw [half]
    cases x.over with
    | true => exact atU
    | false => exact atO
  have qi : q/2<d.visits.length := by
    obtain ⟨inside,_⟩ := List.getElem?_eq_some_iff.mp atQ
    simpa [diagram] using inside
  have qcap : q<2*d.visits.length := by omega
  obtain ⟨y,ydef⟩ : ∃ y : Visit, y=readVisit d (q/2) := ⟨_,rfl⟩
  have atY : (decode d)[q/2]?=some y := by rw [ydef]; exact decoded qi
  have same : KT84.WordTransport.expose y=⟨x.name,!x.over⟩ := by
    rw [KT84.WordTransport.visits,List.getElem?_map,atY] at atQ
    exact Option.some.inj atQ
  have arr : arrive (decide (p%2=1)) (arc d p)=x := by
    rw [xdef,kdef]
    exact arrives (⟨p,cap⟩ : Port d)
  have lea : leave (decide (q%2=1)) (arc d q)=y := by
    rw [ydef]
    exact leaves (⟨q,qcap⟩ : Port d)
  apply decide_eq_true
  rw [arr,lea]
  exact ⟨congrArg KamuiKnot.Sphere.Visit.label same,congrArg KamuiKnot.Sphere.Visit.over same,bit_rule mate bit⟩

theorem high_edge {d : Diagram} {p : Nat} (h : 2=height d (edgeAt d.visits.length p)) :
    high (arc d p)=true := by
  obtain ⟨a,adef⟩ : ∃ a : Nat, a=edgeAt d.visits.length p := ⟨_,rfl⟩
  have shape : high (arc d p)=(decide (0<KT84.Kernel.get d a) && decide (0<KT84.Kernel.get d (after d a))) := by
    rw [adef] <;> rfl
  rw [← adef] at h
  change 2=(if 0<KT84.Kernel.get d a then 1 else 0)+(if 0<KT84.Kernel.get d (after d a) then 1 else 0) at h
  rw [shape]
  by_cases x : 0<KT84.Kernel.get d a
  · by_cases y : 0<KT84.Kernel.get d (after d a)
    · simp [x,y]
    · rw [if_pos x,if_neg y] at h
      omega
  · rw [if_neg x] at h
    split at h <;> omega

/-- The exact residue of a raw type III site on its three traversal edges. -/
theorem triple {d : Diagram} (raw : KT84.LocalCarry.Data d) {p q r : Nat}
    (ok : KT84.Kernel.triangle d p q r=true) :
    ∃ s t u : Bool, corner s (arc d p) t (arc d q)=true ∧ corner t (arc d q) u (arc d r)=true ∧
      corner u (arc d r) s (arc d p)=true ∧
      (high (arc d p)=true ∨ high (arc d q)=true ∨ high (arc d r)=true) := by
  simp only [KT84.Kernel.triangle,Bool.and_eq_true,decide_eq_true_eq] at ok
  have cycle := ok.1.1.1
  have top := ok.2.2.2
  simp only [List.mem_cons,List.not_mem_nil,or_false] at top
  refine ⟨_,_,_,turn raw cycle.1,turn raw cycle.2.1,turn raw cycle.2.2,?_⟩
  rcases top with h|h|h
  · exact .inl (high_edge h)
  · exact .inr (.inl (high_edge h))
  · exact .inr (.inr (high_edge h))

def bits : List Bool := [false,true]
theorem bits_mem (b : Bool) : b∈bits := by cases b <;> simp [bits]

def close (rs : List Arc) (s : Bool) (e : Arc) (t : Bool) (f : Arc) : Bool :=
  bits.all fun u => rs.all fun g => !(corner t f u g && corner u g s e)
def middle (rs : List Arc) (e : Arc) : Bool :=
  bits.all fun s => bits.all fun t => rs.all fun f => !corner s e t f || close rs s e t f
/-- Only edges with two over visits are used as starting points. -/
def scan (rs : List Arc) : Bool := rs.all fun e => !high e || middle rs e

theorem pass {a b : Bool} (h : (!a || b)=true) (ha : a=true) : b=true := by
  cases a with
  | false => exact Bool.noConfusion ha
  | true => exact h

theorem sound {rs : List Arc} (ok : scan rs=true) {e f g : Arc} {s t u : Bool}
    (he : e∈rs) (hf : f∈rs) (hg : g∈rs) (top : high e=true)
    (first : corner s e t f=true) (second : corner t f u g=true) (last : corner u g s e=true) : False := by
  have a : middle rs e=true := pass (List.all_eq_true.mp ok e he) top
  have b : close rs s e t f=true :=
    pass (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp a s (bits_mem s)) t (bits_mem t)) f hf) first
  have c : (!(corner t f u g && corner u g s e))=true :=
    List.all_eq_true.mp (List.all_eq_true.mp b u (bits_mem u)) g hg
  simp [second,last] at c

theorem word_free {rs : List Arc} (ok : scan rs=true) {d : Diagram} (raw : KT84.LocalCarry.Data d) {p q r : Nat}
    (tri : KT84.Kernel.triangle d p q r=true) (inside : ∀ e∈[arc d p,arc d q,arc d r], e∈rs) : False := by
  obtain ⟨s,t,u,a,b,c,top⟩ := triple raw tri
  have hp := inside (arc d p) (by simp)
  have hq := inside (arc d q) (by simp)
  have hr := inside (arc d r) (by simp)
  rcases top with h|h|h
  · exact sound ok hp hq hr h a b c
  · exact sound ok hq hr hp h b c a
  · exact sound ok hr hp hq h c a b

set_option maxHeartbeats 18000000 in
theorem root_free : scan (ring (decode d84))=true := by decide +kernel

/-- Three unchanged root edges never bound a type III triangle, in any
    diagram that contains them. -/
theorem no_root_triangle {d : Diagram} (raw : KT84.LocalCarry.Data d) {p q r : Nat}
    (tri : KT84.Kernel.triangle d p q r=true)
    (inside : ∀ e∈[arc d p,arc d q,arc d r], e∈ring (decode d84)) : False :=
  word_free root_free raw tri inside

#print axioms turn
#print axioms triple
#print axioms word_free
#print axioms no_root_triangle
end KT84.Corners
