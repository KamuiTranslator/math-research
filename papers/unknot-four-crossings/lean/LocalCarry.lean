import LocalInventory

namespace KT84.LocalRotation
open KamuiKnot.Sphere KamuiKnot.Sphere.LabelRotation KT84.LocalInventory
theorem conjugate {g e : Diagram} {pos name : Nat → Nat}
    (old : Occurs g) (new : Occurs e)
    (positions : ∀ i j, pos i=pos j → i=j) (reg : Register g e pos name)
    {p : Nat} (cap : p < 2*g.visits.length) :
    R e (dartMap pos p) = (R g p).map (dartMap pos) := by
  have idx : p/2 < g.visits.length := by omega
  let v := g.visits[p/2]'idx
  have here : g.visits[p/2]? = some v := List.getElem?_eq_getElem idx
  have there := reg.atIndex _ _ here
  have size := old.labels _ (List.mem_of_getElem? here)
  have size' := new.labels _ (List.mem_of_getElem? there)
  have half : dartMap pos p / 2 = pos (p/2) := by unfold dartMap; omega
  have cwidx : v.label-1 < g.cw.length := by omega
  have cw : g.cw[v.label-1]? = some g.cw[v.label-1] := List.getElem?_eq_getElem cwidx
  have cw' := reg.sameHand _ _ _ here cw
  have up := old.once v (List.mem_of_getElem? here) true
  have dn := old.once v (List.mem_of_getElem? here) false
  obtain ⟨o,atO⟩ := hits_witness (by omega : 0 < segOccurrences (segVisitMatches v.label true) g.visits)
  obtain ⟨u',atU⟩ := hits_witness (by omega : 0 < segOccurrences (segVisitMatches v.label false) g.visits)
  have there' : e.visits[(dartMap pos p)/2]? = some (remap name v) := by rw [half]; exact there
  rw [KT84.LocalInventory.read (k:=name v.label) new there' cw' (reg.atIndex _ _ atO) (reg.atIndex _ _ atU),
    KT84.LocalInventory.read (k:=v.label) old here cw atO atU]
  exact slot_carry pos positions _ _ _ _
end KT84.LocalRotation

namespace KT84.LocalCarry
open H7.Raw H7.Raw.Local KT84.Surface KT84.Normal KT84.Offsets
open KT84.WordTransport (visits expose)
open KamuiKnot.Sphere.LabelRotation (Register dartMap R)

structure Data (d : Diagram) : Prop where
  signs : validSigns d = true
  inventory : KT84.LocalInventory.Occurs (diagram d)

theorem of_valid {d : Diagram} (v : Valid d) : Data d := ⟨v.1,KT84.LocalInventory.of_valid v⟩

theorem range {d : Diagram} (raw : Data d) {z : Int} (hz : z ∈ d.visits) :
    0 < z.natAbs ∧ z.natAbs ≤ d.hands.length := by
  let v : KamuiKnot.Sphere.Visit := ⟨z.natAbs,decide (0<z)⟩
  have mem : v ∈ (diagram d).visits := List.mem_map.mpr ⟨z,hz,rfl⟩
  simpa [diagram,v] using raw.inventory.labels v mem

theorem hand {d : Diagram} (vd : Data d) {v : Visit} (mem : v ∈ decode d) :
    (diagram d).cw[v.name-1]? = some (!v.hand) := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp mem
  obtain ⟨pos,cap⟩ := range vd hz
  change z.natAbs ≤ d.hands.length at cap
  have idx : z.natAbs-1 < d.hands.length := by omega
  let h := d.hands[z.natAbs-1]'idx
  have atH : d.hands[z.natAbs-1]? = some h := List.getElem?_eq_getElem idx
  have signed := of_decide_eq_true (List.all_eq_true.mp vd.signs h (List.mem_of_getElem? atH))
  change (d.hands.map (fun x => decide (x<0)))[z.natAbs-1]? = some (!(decide ((d.hands[z.natAbs-1]?.getD 0)>0)))
  rw [List.getElem?_map,atH]
  rcases signed with plus | minus
  · rw [plus]; rfl
  · rw [minus]; rfl

theorem register {d e : Diagram} {l r : Word} {f : Nat → Nat} (vd : Data d) (ve : Data e)
    (src : decode d = l ++ r) (dst : decode e = (r ++ l).map (renamed f)) :
    Register (diagram d) (diagram e) (shift l.length r.length) f := by
  have atIndex (i : Nat) (x : Visit) (hx : (decode d)[i]? = some x) :
      (decode e)[shift l.length r.length i]? = some (renamed f x) := by
    simp only [visit_cut src dst,hx,Option.map_some]
  constructor
  · intro i v hv
    rw [visits,List.getElem?_map] at hv
    cases hit : (decode d)[i]? with
    | none => simp [hit] at hv
    | some x =>
      have idv : expose x = v := by simpa [hit] using hv
      rw [visits,List.getElem?_map,atIndex i x hit,← idv] <;> rfl
  · intro i v h hv cw
    rw [visits,List.getElem?_map] at hv
    cases hit : (decode d)[i]? with
    | none => simp [hit] at hv
    | some x =>
      have idv : expose x = v := by simpa [hit] using hv
      subst v
      have old := hand vd (List.mem_of_getElem? hit)
      have new := hand ve (List.mem_of_getElem? (atIndex i x hit))
      change (diagram d).cw[x.name-1]? = some h at cw
      have bit := Option.some.inj (old.symm.trans cw)
      rw [← bit]
      exact new

open KT84.Kernel KT84.UndoSwap KT84.CyclicPorts KT84.OutputTransport KT84.InverseFamily
open KT84.TriangleCarry (readVisit decoded nodup_image)
theorem carried {d e : Diagram} (vd : Data d) (ve : Data e) (se : Same d e)
    {p q r : Nat} (ok : triangle d p q r = true) :
    ∃ P Q U : Nat, triangle e P Q U = true ∧ Same (output d p q r) (output e P Q U) := by
  obtain ⟨l,z,f,g,src,dst,back,cost⟩ := same_presentation se
  let F := shift l.length z.length
  let M := T l.length z.length
  have ld : d.visits.length = l.length+z.length := by simpa [decode] using congrArg List.length src
  have le : e.visits.length = l.length+z.length := by simpa [decode,Nat.add_comm] using congrArg List.length dst
  have ins {i} (h : i < d.visits.length) : F i < e.visits.length := le.symm ▸ bound (ld ▸ h)
  have pins {u} (h : u < 2*d.visits.length) : M u < 2*e.visits.length := le.symm ▸ bounded (ld ▸ h)
  have atPos {i} (h : i < d.visits.length) : readVisit e (F i) = renamed f (readVisit d i) := by
    apply Option.some.inj
    calc
      some (readVisit e (F i)) = (decode e)[F i]? := (decoded (ins h)).symm
      _ = _ := (visit_cut src dst i).trans (by rw [decoded h] <;> rfl)
  have names {i} (h : i < d.visits.length) :
      (get e (F i)).natAbs = f (get d i).natAbs := congrArg Visit.name (atPos h)
  have sign {i} (h : i < d.visits.length) : (0 < get e (F i)) ↔ (0 < get d i) := by
    have he : decide (0 < get e (F i)) = decide (0 < get d i) := congrArg Visit.over (atPos h)
    constructor
    · intro pos
      exact of_decide_eq_true (he ▸ decide_eq_true pos)
    · intro pos
      exact of_decide_eq_true (he.symm ▸ decide_eq_true pos)
  have heights {i} (h : i < d.visits.length) : height e (F i) = height d i := by
    have nxt : after d i < d.visits.length := Nat.mod_lt _ (by omega)
    have step : after e (F i) = F (after d i) := carry_after ld le h
    simp only [height,step,sign h,sign nxt]
  have decodeMem {i} (h : i < d.visits.length) : readVisit d i ∈ z++l := by
    have m := List.mem_of_getElem? (decoded h)
    rw [src] at m
    exact (cut_mem (show Cut (l++z) (z++l) from ⟨l,z,rfl,rfl⟩) _).mp m
  have reName {i} (hi : i < d.visits.length) :
      g (f (get d i).natAbs) = (get d i).natAbs := back _ (decodeMem hi)
  have reg := register vd ve src dst
  have turn {a b : Nat} (old : KamuiKnot.Sphere.faceNext (diagram d) a = some b) :
      KamuiKnot.Sphere.faceNext (diagram e) (M a) = some (M b) := by
    have cap := port_bound old
    let A : KT84.Ports.Port d := ⟨a,cap⟩
    have mate : KT84.Reverse.J d a < 2*(diagram d).visits.length := by
      simpa [diagram] using KT84.Ports.j_bound A
    have rot := KT84.LocalRotation.conjugate vd.inventory ve.inventory (injective _ _) reg mate
    rw [face_rule d a cap] at old
    rw [old] at rot
    rw [face_rule e (M a) (pins cap),carry_mate ld le cap]
    exact rot
  simp only [triangle,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨cycle,distinct⟩,free⟩,order⟩ := ok
  have hp := port_bound cycle.1
  have hq := port_bound cycle.2.1
  have hr := port_bound cycle.2.2
  have vp : p/2<d.visits.length := by omega
  have vq : q/2<d.visits.length := by omega
  have vr : r/2<d.visits.length := by omega
  let a := edgeAt d.visits.length p
  let b := edgeAt d.visits.length q
  let c := edgeAt d.visits.length r
  have ha : a<d.visits.length := edge_bound hp
  have hb : b<d.visits.length := edge_bound hq
  have hc : c<d.visits.length := edge_bound hr
  have edge {i} (cap : i < 2*d.visits.length) : edgeAt e.visits.length (M i) = F (edgeAt d.visits.length i) := by
    rw [le.trans ld.symm]
    exact carry_edge ld cap
  refine ⟨M p,M q,M r,?_,?_⟩
  · simp only [triangle,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨⟨⟨⟨turn cycle.1,turn cycle.2.1,turn cycle.2.2⟩,?_,?_⟩,?_⟩,?_⟩
    · exact nodup_image M distinct.1 (fun _ _ _ _ h => KamuiKnot.Sphere.LabelRotation.dart_injective (injective _ _) h)
    · have inherited (i : Nat) (hi : i∈[(get d (p/2)).natAbs,(get d (q/2)).natAbs,(get d (r/2)).natAbs]) :
          g (f i) = i := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
        rcases hi with eq|eq|eq
        · exact eq.symm ▸ reName vp
        · exact eq.symm ▸ reName vq
        · exact eq.symm ▸ reName vr
      have mapped := nodup_image f distinct.2 (fun i hi j hj eq =>
        (inherited i hi).symm.trans ((congrArg g eq).trans (inherited j hj)))
      simp only [M,half]
      change [(get e (F (p/2))).natAbs,(get e (F (q/2))).natAbs,(get e (F (r/2))).natAbs].Nodup
      rw [names vp,names vq,names vr]
      exact mapped
    · rw [edge hp,edge hq,edge hr,carry_after ld le ha,carry_after ld le hb,carry_after ld le hc]
      exact nodup_image F free (fun _ _ _ _ h => injective _ _ _ _ h)
    · rw [edge hp,edge hq,edge hr,heights ha,heights hb,heights hc]
      exact order
  · simp only [output,edge hp,edge hq,edge hr]
    exact carry_word src dst back ha hb hc cost


theorem transfer {high repr y : Diagram} (toRepr : Same high repr) (raw : Data repr)
    (move : KT84.Guarded.relation.third high y) :
    ∃ p q r : Nat, triangle repr p q r = true ∧ Same (output repr p q r) y := by
  obtain ⟨x,y',z,ok,land⟩ := KT84.TriangleCarry.all_third high y move
  obtain ⟨p,q,r,moved,eq⟩ := carried (of_valid move.1) raw toRepr ok
  exact ⟨p,q,r,moved,KT84.Equivalence.same_trans (KT84.Equivalence.same_sym eq) land⟩

#print axioms KT84.LocalRotation.conjugate
#print axioms register
#print axioms carried
#print axioms transfer
end KT84.LocalCarry
