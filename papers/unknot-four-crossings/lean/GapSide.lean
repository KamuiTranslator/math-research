import GapDown
import GapSwap
import Corners

namespace KT84.GapSide
open H7.Raw H7.Raw.Local KT84.StartDown KT84.GapChart KT84.GapErase KT84.Guarded
open KT84.Kernel (edgeAt after output)
open KT84.UndoSwap (port_bound edge_bound)
open KT84.ShadowEdges (arc names)
open KT84.FaceLabels (pair)
open KT84.Normal (Cut single_cut)
open KT84.GapSwap (Held flip_held)
open KT84.Corners (corner arrive leave high)
open KT84.TriangleCarry (decoded)

/-- One name map presents a member on a chart, with no diagram assumed
    for the chart word itself. -/
theorem present {w : Word} (inside : FamilyWord w) :
    ∃ (c : Chart) (f : Nat → Nat), Cut (w.map (renamed f)) c.word ∧
      ∀ u∈w, ∀ v∈w, f u.name=f v.name → u.name=v.name := by
  obtain ⟨c,eq⟩ := inside
  obtain ⟨t,⟨l,r,src,mid⟩,f,g,dst,back⟩ := single_cut eq
  have move {u : Visit} (h : u∈w) : u∈t := by
    rw [src] at h
    rw [mid]
    rcases List.mem_append.mp h with a|a
    · exact List.mem_append.mpr (.inr a)
    · exact List.mem_append.mpr (.inl a)
  refine ⟨c,f,⟨l.map (renamed f),r.map (renamed f),?_,?_⟩,?_⟩
  · rw [src]
    simp
  · rw [dst,mid]
    simp
  · intro u hu v hv same
    exact (back u (move hu)).symm.trans ((congrArg g same).trans (back v (move hv)))

theorem ring_image {w v : Word} {f : Nat → Nat} (cut : Cut (w.map (renamed f)) v) {e : Arc}
    (he : e∈ring w) : both (renamed f) e∈ring v := by
  obtain ⟨l,r,src,dst⟩ := cut
  have first : both (renamed f) e∈ring (w.map (renamed f)) := by
    rw [ring_map]
    exact List.mem_map.mpr ⟨e,he,rfl⟩
  rw [src] at first
  rw [dst]
  exact (KT84.StartDown.cut_mem l r _).mp first

theorem pair_image (f : Nat → Nat) {e : Arc} {a b : Nat} (h : pair (names e) a b) :
    pair (names (both (renamed f) e)) (f a) (f b) := by
  rcases h with ⟨l,r⟩|⟨l,r⟩
  · exact .inl ⟨congrArg f l,congrArg f r⟩
  · exact .inr ⟨congrArg f l,congrArg f r⟩

theorem corner_image (f : Nat → Nat) {s t : Bool} {e j : Arc} (h : corner s e t j=true) :
    corner s (both (renamed f) e) t (both (renamed f) j)=true := by
  have rule := of_decide_eq_true h
  have arr : arrive s (both (renamed f) e)=renamed f (arrive s e) := by cases s <;> rfl
  have lea : leave t (both (renamed f) j)=renamed f (leave t j) := by cases t <;> rfl
  apply decide_eq_true
  rw [arr,lea]
  exact ⟨congrArg f rule.1,rule.2.1,rule.2.2⟩

/-- Both ends of a paired edge inherit freshness and the owner. -/
theorem ends {f : Nat → Nat} {o : Nat → Arc} {g e : Arc} {a b : Nat} (h : pair (names e) a b)
    (fa : 84<f a) (fb : 84<f b) (oa : o (f a)=g) (ob : o (f b)=g) :
    (84<f e.1.name ∧ o (f e.1.name)=g) ∧ (84<f e.2.name ∧ o (f e.2.name)=g) := by
  rcases h with ⟨l,r⟩|⟨l,r⟩
  · have l' : e.1.name=a := l
    have r' : e.2.name=b := r
    rw [l',r']
    exact ⟨⟨fa,oa⟩,⟨fb,ob⟩⟩
  · have l' : e.1.name=b := l
    have r' : e.2.name=a := r
    rw [l',r']
    exact ⟨⟨fb,ob⟩,⟨fa,oa⟩⟩

theorem vertex_name {w : Word} {e : Arc} (he : e∈ring w) {a b : Nat} (h : pair (names e) a b) :
    (∃ u∈w, u.name=a) ∧ ∃ u∈w, u.name=b := by
  have v := vertices he
  rcases h with ⟨l,r⟩|⟨l,r⟩
  · exact ⟨⟨e.1,v.1,l⟩,⟨e.2,v.2,r⟩⟩
  · exact ⟨⟨e.2,v.2,r⟩,⟨e.1,v.1,l⟩⟩

/-- A raw type III output of a member is a member, at any crossing number. -/
theorem raw_third {d : Diagram} (raw : KT84.LocalCarry.Data d) (inside : Family d) {p q r : Nat}
    (ok : KT84.Kernel.triangle d p q r=true) : Family (output d p q r) := by
  obtain ⟨c,f,cut,inj⟩ := present inside
  obtain ⟨hx,hy,hz,A,B,C,dist,ab,bc,ca⟩ := KT84.NormalSide.actual_edges raw.inventory ok
  obtain ⟨⟨u,hu,uA⟩,⟨v,hv,vB⟩⟩ := vertex_name hx ab
  obtain ⟨_,⟨w,hw,wC⟩⟩ := vertex_name hy bc
  have apart {i j : Nat} {s t : Visit} (hs : s∈decode d) (ht : t∈decode d) (si : s.name=i) (tj : t.name=j)
      (ne : i≠j) : f i≠f j := by
    intro same
    apply ne
    rw [← si,← tj]
    exact inj s hs t ht (by rw [si,tj]; exact same)
  have AB : A≠B := fun same => (List.nodup_cons.mp dist).1 (by simp [same])
  have AC : A≠C := fun same => (List.nodup_cons.mp dist).1 (by simp [same])
  have BC : B≠C := fun same => (List.nodup_cons.mp (List.nodup_cons.mp dist).2).1 (by simp [same])
  have distinct : [f A,f B,f C].Nodup := by
    have x := apart hu hv uA vB AB
    have y := apart hu hw uA wC AC
    have z := apart hv hw vB wC BC
    simp [x,y,z]
  have ex := ring_image cut hx
  have ey := ring_image cut hy
  have ez := ring_image cut hz
  have px := pair_image f ab
  have py := pair_image f bc
  have pz := pair_image f ca
  rcases KT84.GapSites.monochrome ex ey ez distinct px py pz with ⟨oa,ob,oc⟩|⟨na,nb,nc,ownAB,ownBC⟩
  · exfalso
    obtain ⟨s,t,m,one,two,three,top⟩ := KT84.Corners.triple raw ok
    have X := (KT84.GapSites.old_pair ex oa ob px).1
    have Y := (KT84.GapSites.old_pair ey ob oc py).1
    have Z := (KT84.GapSites.old_pair ez oc oa pz).1
    have one' := corner_image f one
    have two' := corner_image f two
    have three' := corner_image f three
    rcases top with h|h|h
    · exact KT84.Corners.sound KT84.Corners.root_free X Y Z h one' two' three'
    · exact KT84.Corners.sound KT84.Corners.root_free Y Z X h two' three' one'
    · exact KT84.Corners.sound KT84.Corners.root_free Z X Y h three' one' two'
  · have E₁ := ends (f:=f) (o:=c.owner) (g:=c.owner (f C)) ab na nb (ownAB.trans ownBC) ownBC
    have E₂ := ends (f:=f) (o:=c.owner) (g:=c.owner (f C)) bc nb nc ownBC rfl
    have E₃ := ends (f:=f) (o:=c.owner) (g:=c.owner (f C)) ca nc na rfl (ownAB.trans ownBC)
    have held : Held f c.owner (decode d) := ⟨c,rfl,cut⟩
    simp only [KT84.Kernel.triangle,Bool.and_eq_true,decide_eq_true_eq] at ok
    have cycle := ok.1.1.1
    have free := ok.1.2
    have ha := edge_bound (port_bound cycle.1)
    have hb := edge_bound (port_bound cycle.2.1)
    have hc := edge_bound (port_bound cycle.2.2)
    have wrap {i : Nat} (h : i<d.visits.length) : after d i<d.visits.length := Nat.mod_lt _ (by omega)
    have read {i : Nat} (h : i<d.visits.length) {t : Visit} (hit : (decode d)[i]?=some t)
        (known : 84<f (KT84.TriangleCarry.readVisit d i).name ∧
          c.owner (f (KT84.TriangleCarry.readVisit d i).name)=c.owner (f C)) :
        84<f t.name ∧ c.owner (f t.name)=c.owner (f C) := by
      have eq : KT84.TriangleCarry.readVisit d i=t := Option.some.inj ((decoded h).symm.trans hit)
      rw [← eq]
      exact known
    obtain ⟨c',_,cut'⟩ := flip_held (g:=c.owner (f C)) held ha hb hc free (by
      intro i hi t hit
      simp only [KT84.UndoSwap.six,List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
      · exact read ha hit E₁.1
      · exact read (wrap ha) hit E₁.2
      · exact read hb hit E₂.1
      · exact read (wrap hb) hit E₂.2
      · exact read hc hit E₃.1
      · exact read (wrap hc) hit E₃.2)
    obtain ⟨l,m,src,dst⟩ := cut'
    have keep : ∀ a∈decode (output d p q r), ∀ b∈decode (output d p q r), f a.name=f b.name → a.name=b.name := by
      have old {a : Visit} (h : a∈decode (output d p q r)) : a∈decode d := by
        obtain ⟨i,hit'⟩ := KT84.OutputTransport.index_of_mem h
        have hi : i<d.visits.length := by
          obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hit'
          simpa only [output,KT84.Kernel.flip3,decode,List.length_map,List.length_range] using lt
        have place : (decode (output d p q r))[i]?=_ := KT84.OutputTransport.flip_word ha hb hc hi
        exact List.mem_of_getElem? (place.symm.trans hit')
      intro a hA b hB same
      exact inj a (old hA) b (old hB) same
    refine ⟨c',.chain (.relabel _ f keep) ?_⟩
    have src' : (decode (output d p q r)).map (renamed f)=l++m := src
    rw [src',dst]
    exact .cut l m

/-- Both orientations are covered, since the guarded relation is reduced
    to a raw triangle of its source. -/
theorem third {x y : Diagram} (inside : Family x) (step : relation.third x y) : Family y := by
  obtain ⟨p,q,r,ok,eq⟩ := KT84.TriangleCarry.all_third _ _ step
  exact KT84.GapDown.same eq (raw_third (KT84.LocalCarry.of_valid step.1) inside ok)

/-- Consequence for the pair of horizontal and descending moves. -/
theorem quiet {x y : Diagram} (inside : Family x) (step : relation.lower x y ∨ relation.third x y) : Family y :=
  step.elim (KT84.GapDown.lower inside) (third inside)

#print axioms present
#print axioms raw_third
#print axioms third
#print axioms quiet
end KT84.GapSide
