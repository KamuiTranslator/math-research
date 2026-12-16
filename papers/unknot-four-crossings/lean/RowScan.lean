import Corners

namespace KT84.RowScan
open H7.Raw H7.Raw.Local KT84.Surface KT84.Kernel KT84.StartDown KT84.Guarded KT84.Corners
open KT84.UndoSwap (port_bound edge_bound σ six)
open KT84.ShadowEdges (arc actual_arc)
open KT84.TriangleCarry (readVisit decoded)
open KamuiKnot.Sphere.LabelRotation (unique_find)

/-- The port bit after a corner is forced by the arriving visit. -/
def bitOf (s : Bool) (v : Visit) : Bool := Bool.xor (Bool.xor (!s) v.hand) (!v.over)
def near (rs : List Arc) (v : Visit) (t : Bool) : List Arc :=
  rs.filter fun f => decide ((leave t f).name=v.name ∧ (leave t f).over=(!v.over))
def lev (e : Arc) : Nat := (if e.1.over=true then 1 else 0)+(if e.2.over=true then 1 else 0)
def spread (f g : Arc) : Prop := (lev f=0 ∧ lev g=1) ∨ (lev f=1 ∧ lev g=0)
instance (f g : Arc) : Decidable (spread f g) := by unfold spread; infer_instance

/-- All closed corner triples whose first edge has two over visits and
    whose other levels are zero and one. -/
def hits (rs : List Arc) : List (Arc × Arc × Arc) :=
  (rs.filter fun e => decide (lev e=2)).flatMap fun e =>
    bits.flatMap fun s =>
      (near rs (arrive s e) (bitOf s (arrive s e))).flatMap fun f =>
        ((near rs (arrive (bitOf s (arrive s e)) f)
            (bitOf (bitOf s (arrive s e)) (arrive (bitOf s (arrive s e)) f))).filter fun g =>
          corner (bitOf (bitOf s (arrive s e)) (arrive (bitOf s (arrive s e)) f)) g s e &&
            decide (spread f g)).map fun g => (e,f,g)

theorem andUp {a b : Bool} (x : a=true) (y : b=true) : (a && b)=true := by
  subst x
  subst y
  rfl

theorem corner_near {rs : List Arc} {s t : Bool} {e f : Arc} (hf : f∈rs) (h : corner s e t f=true) :
    t=bitOf s (arrive s e) ∧ f∈near rs (arrive s e) t := by
  have rule := of_decide_eq_true h
  exact ⟨rule.2.2,List.mem_filter.mpr ⟨hf,decide_eq_true ⟨rule.1,rule.2.1⟩⟩⟩

theorem hit_mem {rs : List Arc} {e f g : Arc} {s t u : Bool} (he : e∈rs) (hf : f∈rs) (hg : g∈rs)
    (top : lev e=2) (rest : spread f g) (first : corner s e t f=true) (second : corner t f u g=true)
    (last : corner u g s e=true) : (e,f,g)∈hits rs := by
  obtain ⟨ht,nf⟩ := corner_near hf first
  obtain ⟨hu,ng⟩ := corner_near hg second
  subst hu
  subst ht
  unfold hits
  apply List.mem_flatMap.mpr
  refine ⟨e,List.mem_filter.mpr ⟨he,decide_eq_true top⟩,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨s,bits_mem s,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨f,nf,?_⟩
  apply List.mem_map.mpr
  refine ⟨g,List.mem_filter.mpr ⟨ng,?_⟩,rfl⟩
  exact andUp last (decide_eq_true rest)

def arcAt (d : Diagram) (i : Nat) : Arc := (readVisit d i,readVisit d (after d i))

def port (d : Diagram) (p : Nat) : Arc := arcAt d (edgeAt d.visits.length p)

theorem lev_edge (d : Diagram) (i : Nat) : lev (arcAt d i)=height d i := by
  change (if decide (0<KT84.Kernel.get d i)=true then 1 else 0)+
      (if decide (0<KT84.Kernel.get d (after d i))=true then 1 else 0)=
    (if 0<KT84.Kernel.get d i then 1 else 0)+(if 0<KT84.Kernel.get d (after d i) then 1 else 0)
  by_cases x : 0<KT84.Kernel.get d i <;> by_cases y : 0<KT84.Kernel.get d (after d i) <;> simp [x,y]

theorem levels {x y z : Nat} (zero : 0=x ∨ 0=y ∨ 0=z) (one : 1=x ∨ 1=y ∨ 1=z) (two : 2=x ∨ 2=y ∨ 2=z) :
    (x=2 ∧ ((y=0 ∧ z=1) ∨ (y=1 ∧ z=0))) ∨ (y=2 ∧ ((z=0 ∧ x=1) ∨ (z=1 ∧ x=0))) ∨
      (z=2 ∧ ((x=0 ∧ y=1) ∨ (x=1 ∧ y=0))) := by omega

/-- Every raw type III site of the diagram occurs among the word hits, up
    to the choice of its first edge. -/
theorem complete {d : Diagram} (raw : KT84.LocalCarry.Data d) {p q r : Nat}
    (ok : KT84.Kernel.triangle d p q r=true) :
    (port d p,port d q,port d r)∈hits (ring (decode d)) ∨
      (port d q,port d r,port d p)∈hits (ring (decode d)) ∨
      (port d r,port d p,port d q)∈hits (ring (decode d)) := by
  obtain ⟨s,t,u,a,b,c,_⟩ := triple raw ok
  simp only [KT84.Kernel.triangle,Bool.and_eq_true,decide_eq_true_eq] at ok
  have cycle := ok.1.1.1
  have zero := ok.2.1
  have one := ok.2.2.1
  have two := ok.2.2.2
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zero one two
  have hp : port d p∈ring (decode d) := actual_arc (port_bound cycle.1)
  have hq : port d q∈ring (decode d) := actual_arc (port_bound cycle.2.1)
  have hr : port d r∈ring (decode d) := actual_arc (port_bound cycle.2.2)
  have which := levels zero one two
  rw [← lev_edge,← lev_edge,← lev_edge] at which
  rcases which with ⟨top,rest⟩|⟨top,rest⟩|⟨top,rest⟩
  · exact .inl (hit_mem hp hq hr top rest a b c)
  · exact .inr (.inl (hit_mem hq hr hp top rest b c a))
  · exact .inr (.inr (hit_mem hr hp hq top rest c a b))

/-- With complete incidence a visit determines its position. -/
theorem position {d : Diagram} (raw : KT84.LocalCarry.Data d) {a b : Nat} (ha : a<d.visits.length)
    (hb : b<d.visits.length) (same : arcAt d a=arcAt d b) : a=b := by
  have eq : readVisit d a=readVisit d b := congrArg Prod.fst same
  obtain ⟨x,xdef⟩ : ∃ x : Visit, x=readVisit d a := ⟨_,rfl⟩
  have place {i : Nat} (hi : i<d.visits.length) (val : readVisit d i=x) :
      (diagram d).visits[i]?=some ⟨x.name,x.over⟩ := by
    rw [KT84.WordTransport.visits,List.getElem?_map,decoded hi,val] <;> rfl
  have pa := place ha xdef.symm
  have pb := place hb (eq.symm.trans xdef.symm)
  have single : segOccurrences (segVisitMatches x.name x.over) (diagram d).visits=1 :=
    raw.inventory.once _ (List.mem_of_getElem? pa) x.over
  have fa := unique_find 0 single pa
  have fb := unique_find 0 single pb
  have final := Option.some.inj (fa.symm.trans fb)
  omega

theorem turn_free {d : Diagram} {a b c : Nat} (free : (six d a b c).Nodup) : (six d b c a).Nodup := by
  simp [six] at free ⊢
  grind

theorem turn_swap {d : Diagram} {a b c : Nat} (free : (six d a b c).Nodup) : flip3 d a b c=flip3 d b c a := by
  have same (i : Nat) : σ d a b c i=σ d b c a i := by
    have vals : i=a ∨ i=after d a ∨ i=b ∨ i=after d b ∨ i=c ∨ i=after d c ∨ i∉six d a b c := by
      simp [six]
      grind
    simp [six] at free
    first
    | (unfold σ exch; grind (splits := 24))
    | (rcases vals with e|e|e|e|e|e|e
       all_goals simp [σ,exch,six] at *
       all_goals grind (splits := 24))
  have funs : (fun i => KT84.Kernel.get d (σ d a b c i))=(fun i => KT84.Kernel.get d (σ d b c a i)) := by
    funext i
    rw [same i]
  change (⟨(List.range d.visits.length).map (fun i => KT84.Kernel.get d (σ d a b c i)),d.hands⟩ : Diagram)=
    ⟨(List.range d.visits.length).map (fun i => KT84.Kernel.get d (σ d b c a i)),d.hands⟩
  rw [funs]

/-- Proposed sites are three traversal edge positions. Every word hit must
    be one of them. -/
def check (d : Diagram) (sites : List (Nat × Nat × Nat)) : Bool :=
  (hits (ring (decode d))).all fun h => sites.any fun s =>
    decide ((s.1<d.visits.length ∧ s.2.1<d.visits.length ∧ s.2.2<d.visits.length) ∧
      (arcAt d s.1,arcAt d s.2.1,arcAt d s.2.2)=h)

theorem pick {d : Diagram} (raw : KT84.LocalCarry.Data d) {sites : List (Nat × Nat × Nat)}
    (ok : check d sites=true) {i j k : Nat} (hi : i<d.visits.length) (hj : j<d.visits.length)
    (hk : k<d.visits.length) (mem : (arcAt d i,arcAt d j,arcAt d k)∈hits (ring (decode d))) :
    (i,j,k)∈sites := by
  obtain ⟨s,hs,test⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok _ mem)
  obtain ⟨⟨a,b,c⟩,eq⟩ := of_decide_eq_true test
  have one := position raw a hi (congrArg Prod.fst eq)
  have two := position raw b hj (congrArg (fun z => z.2.1) eq)
  have three := position raw c hk (congrArg (fun z => z.2.2) eq)
  have whole : s=(i,j,k) := Prod.ext one (Prod.ext two three)
  rw [← whole]
  exact hs

/-- One word scan of a valid representative covers every actual type III
    move of every diagram with the same orbit, in both directions. -/
theorem third {d x y : Diagram} {sites : List (Nat × Nat × Nat)} (vd : Valid d) (same : Same x d)
    (ok : check d sites=true) (move : relation.third x y) :
    ∃ s∈sites, Same (flip3 d s.1 s.2.1 s.2.2) y := by
  have raw := KT84.LocalCarry.of_valid vd
  obtain ⟨p,q,r,tri,land⟩ := KT84.LocalCarry.transfer same raw move
  have found := complete raw tri
  simp only [KT84.Kernel.triangle,Bool.and_eq_true,decide_eq_true_eq] at tri
  have cycle := tri.1.1.1
  have free : (six d (edgeAt d.visits.length p) (edgeAt d.visits.length q) (edgeAt d.visits.length r)).Nodup := tri.1.2
  have hp := edge_bound (port_bound cycle.1)
  have hq := edge_bound (port_bound cycle.2.1)
  have hr := edge_bound (port_bound cycle.2.2)
  have out : Same (flip3 d (edgeAt d.visits.length p) (edgeAt d.visits.length q) (edgeAt d.visits.length r)) y := land
  rcases found with h|h|h
  · exact ⟨_,pick raw ok hp hq hr h,out⟩
  · refine ⟨_,pick raw ok hq hr hp h,?_⟩
    rw [turn_swap free] at out
    exact out
  · refine ⟨_,pick raw ok hr hp hq h,?_⟩
    rw [turn_swap free,turn_swap (turn_free free)] at out
    exact out

theorem quiet {d x y : Diagram} (vd : Valid d) (same : Same x d) (ok : check d []=true)
    (move : relation.third x y) : False := by
  obtain ⟨_,mem,_⟩ := third vd same ok move
  exact List.not_mem_nil mem

#print axioms complete
#print axioms pick
#print axioms third
#print axioms quiet
end KT84.RowScan
