import SharedRotation
import Endpoints
import OutputTransport
import Bind13

namespace KT84.InverseFamily
open H7.Raw H7.Raw.Local KT84.Surface KT84.Kernel KT84.Ports KT84.UndoSwap KT84.Endpoints
open KamuiKnot.Sphere.LabelRotation (R dartMap opposite)

theorem cap_E {d : Diagram} (p : Port d) : opposite p.val < 2*d.visits.length := by
  have h := p.isLt
  unfold opposite
  omega

theorem flip_corner {d : Diagram} {a b c : Nat} (ha : a < d.visits.length)
    (hb : b < d.visits.length) (hc : c < d.visits.length) (free : (six d a b c).Nodup)
    (vd : Valid d) (ve : Valid (flip3 d a b c)) (p q : Port d)
    (hp : edgeAt d.visits.length p.val ∈ [a,b,c]) (hq : edgeAt d.visits.length q.val ∈ [a,b,c])
    (old : KamuiKnot.Sphere.faceNext (diagram d) p.val = some q.val) :
    KamuiKnot.Sphere.faceNext (diagram (flip3 d a b c)) (j p).val = some (j q).val := by
  let f := σ d a b c
  let e := flip3 d a b c
  have len : e.visits.length = d.visits.length := by simp [e,flip3]
  have jnew : KT84.Reverse.J e (j p).val = p.val := by
    have v := congrArg Fin.val (j_twice p)
    change KT84.Reverse.J d (j p).val = p.val at v
    simpa only [KT84.Reverse.J,len] using v
  have jp : dartMap f (opposite (j p).val) = p.val := by
    change lift f (E (j p).val) = p.val
    rw [lift_e,(active_ports p free hp).2,e_twice]
  have jq : dartMap f (opposite q.val) = (j q).val := by
    change lift f (E q.val) = (j q).val
    rw [lift_e,(active_ports q free hq).1,e_twice]
  rw [face_rule d p.val p.isLt] at old
  obtain ⟨t,tok⟩ := vd.2
  have opp := KamuiKnot.Sphere.LabelRotation.commute_E (KamuiKnot.Sphere.check_sound _ _ tok).1
    (p := (j p).val) (by simpa [diagram] using (j p).isLt)
  change R (diagram d) (j p).val = some q.val at old
  rw [old] at opp
  have tr := KT84.SwapRotation.flip_conjugate vd ve ha hb hc free (opposite (j p).val) (cap_E (j p))
  change R (diagram e) (dartMap f (opposite (j p).val)) = _ at tr
  rw [jp,opp] at tr
  change R (diagram e) p.val = some (dartMap f (opposite q.val)) at tr
  rw [jq] at tr
  rw [face_rule e (j p).val (len.symm ▸ (j p).isLt),jnew]
  exact tr

theorem flip_height {d : Diagram} {a b c i : Nat} (hi : i<d.visits.length)
    (free : (six d a b c).Nodup) (used : i∈[a,b,c]) :
    height (flip3 d a b c) i = height d i := by
  have e := exchanges free used
  have nxt : after d i < d.visits.length := Nat.mod_lt _ (by omega)
  have same : after (flip3 d a b c) i = after d i := by simp [after,flip3]
  simp only [height,same,read_flip d a b c i hi,read_flip d a b c _ nxt,e.1,e.2]
  omega

theorem flip_label {d : Diagram} {a b c : Nat} (p : Port d)
    (free : (six d a b c).Nodup) (used : edgeAt d.visits.length p.val ∈ [a,b,c]) :
    get (flip3 d a b c) ((j p).val/2) = get d (p.val/2) := by
  have h := (j p).isLt
  rw [read_flip _ _ _ _ _ (by omega),(swallows p free used).2]

theorem inject_j {d : Diagram} (p q : Port d) (eq : (j p).val = (j q).val) : p.val=q.val := by
  have e := congrArg (fun t : Port d => j t) (Fin.ext eq)
  simp only [j_twice] at e
  exact congrArg Fin.val e

theorem inverse {d : Diagram} (p q r : Port d)
    (vd : Valid d) (ve : Valid (output d p q r)) (ok : triangle d p q r = true) :
    triangle (output d p q r) (j p) (j q) (j r) = true ∧
    output (output d p q r) (j p) (j q) (j r) = d := by
  refine ⟨?_,undo_output p q r ok⟩
  let a := edgeAt d.visits.length p.val
  let b := edgeAt d.visits.length q.val
  let c := edgeAt d.visits.length r.val
  let e := flip3 d a b c
  have ha : a < d.visits.length := edge_bound p.isLt
  have hb : b < d.visits.length := edge_bound q.isLt
  have hc : c < d.visits.length := edge_bound r.isLt
  have ap : a∈[a,b,c] := by simp
  have bp : b∈[a,b,c] := by simp
  have cp : c∈[a,b,c] := by simp
  simp only [triangle,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨turns,distinct⟩,sixFree⟩,levels⟩ := ok
  have free : (six d a b c).Nodup := sixFree
  have xy := flip_corner ha hb hc free vd ve p q ap bp turns.1
  have yz := flip_corner ha hb hc free vd ve q r bp cp turns.2.1
  have zx := flip_corner ha hb hc free vd ve r p cp ap turns.2.2
  have ports : [(j p).val,(j q).val,(j r).val].Nodup := by
    have old := distinct.1
    simp only [List.nodup_cons,List.mem_cons,List.mem_singleton,List.not_mem_nil,not_false_eq_true,
      List.nodup_nil,and_true,not_or] at old ⊢
    grind [inject_j]
  have len : e.visits.length = d.visits.length := by simp [e,flip3]
  have after' (i : Nat) : after e i = after d i := by simp [after,len]
  change triangle e (j p) (j q) (j r) = true
  simp only [triangle,Bool.and_eq_true,decide_eq_true_eq,len,same_edge,after']
  refine ⟨⟨⟨⟨xy,yz,zx⟩,ports,?_⟩,sixFree⟩,?_⟩
  · simp only [e,flip_label p free ap,flip_label q free bp,flip_label r free cp]
    exact distinct.2
  · change 0 ∈ [height e a,height e b,height e c] ∧ 1 ∈ [height e a,height e b,height e c] ∧
      2 ∈ [height e a,height e b,height e c]
    simp only [e,flip_height ha free ap,flip_height hb free bp,flip_height hc free cp]
    exact levels

theorem reverse_direct {d e : Diagram} (s : KT84.Guarded.directTriangle d e) :
    KT84.Guarded.directTriangle e d := by
  obtain ⟨x,p,q,r,vx,dx,f,vy,ye⟩ := s
  have props := f
  simp only [triangle,Bool.and_eq_true,decide_eq_true_eq] at props
  have turns := props.1.1.1
  let P : Port x := ⟨p,port_bound turns.1⟩
  let Q : Port x := ⟨q,port_bound turns.2.1⟩
  let U : Port x := ⟨r,port_bound turns.2.2⟩
  have rev := inverse P Q U vx vy f
  exact ⟨output x p q r,(j P).val,(j Q).val,(j U).val,vy,KT84.Equivalence.same_sym ye,rev.1,
    rev.2.symm ▸ vx,rev.2.symm ▸ KT84.Equivalence.same_sym dx⟩

end KT84.InverseFamily
namespace KT84.WordTransport
open H7.Raw H7.Raw.Local KT84.Surface KT84.Normal KT84.Offsets
open KamuiKnot.Sphere.LabelRotation (Register remap dartMap R)

def expose (u : Visit) : KamuiKnot.Sphere.Visit := ⟨u.name,u.over⟩

theorem visits (d : Diagram) : (diagram d).visits = (decode d).map expose := by
  simp [diagram,decode,List.map_map,expose,Function.comp_def]

/-- Positive label bounds and an actual ±1 hand convert the positive
    decoder bit into exactly the complementary clockwise convention. -/
theorem hand {d : Diagram} (vd : Valid d) {v : Visit} (mem : v ∈ decode d) :
    (diagram d).cw[v.name-1]? = some (!v.hand) := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp mem
  obtain ⟨pos,cap⟩ := KT84.Inventory.labels vd z hz
  change z.natAbs ≤ d.hands.length at cap
  have idx : z.natAbs-1 < d.hands.length := by omega
  let h := d.hands[z.natAbs-1]'idx
  have atH : d.hands[z.natAbs-1]? = some h := List.getElem?_eq_getElem idx
  have signed := of_decide_eq_true (List.all_eq_true.mp vd.1 h (List.mem_of_getElem? atH))
  change (d.hands.map (fun x => decide (x<0)))[z.natAbs-1]? = some (!(decide ((d.hands[z.natAbs-1]?.getD 0)>0)))
  rw [List.getElem?_map,atH]
  rcases signed with plus | minus
  · rw [plus]; rfl
  · rw [minus]; rfl

theorem register {d e : Diagram} {l r : Word} {f : Nat → Nat} (vd : Valid d) (ve : Valid e)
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

/-- An arbitrary inductive Same now gives an actual conjugacy of R at
    every valid port of the first diagram. No geometric guard on a word
    inside the Orbit induction. J and the output word are separate. -/
theorem same_rotation {d e : Diagram} (vd : Valid d) (ve : Valid e) (same : Same d e) :
    ∃ (l r : Word) (f : Nat → Nat), decode d=l++r ∧ decode e=(r++l).map (renamed f) ∧
      ∀ p, p < 2*d.visits.length →
        R (diagram e) (dartMap (shift l.length r.length) p) =
        (R (diagram d) p).map (dartMap (shift l.length r.length)) := by
  obtain ⟨l,r,f,g,src,dst,_,_⟩ := same_presentation same
  refine ⟨l,r,f,src,dst,?_⟩
  have reg := register vd ve src dst
  obtain ⟨t,vt⟩ := vd.2
  obtain ⟨u,vu⟩ := ve.2
  intro p hp
  exact KamuiKnot.Sphere.LabelRotation.conjugate (KamuiKnot.Sphere.check_sound _ _ vt).1
    (KamuiKnot.Sphere.check_sound _ _ vu).1 (injective _ _) reg (by simpa [diagram] using hp)

end KT84.WordTransport
namespace KT84.TriangleCarry
open H7.Raw H7.Raw.Local KT84.Surface KT84.Kernel KT84.UndoSwap KT84.Offsets KT84.CyclicPorts
open KT84.Normal KT84.WordTransport KT84.OutputTransport KT84.InverseFamily
open KamuiKnot.Sphere.LabelRotation (R dartMap)

def readVisit (d : Diagram) (i : Nat) : Visit :=
  ⟨(get d i).natAbs, decide (0 < get d i), decide (0 < d.hands[(get d i).natAbs-1]?.getD 0)⟩

theorem decoded {d : Diagram} {i : Nat} (cap : i < d.visits.length) :
    (decode d)[i]? = some (readVisit d i) := by
  simp [decode,readVisit,KT84.Kernel.get,List.getElem?_eq_getElem cap]

theorem nodup_image {α β : Type} (f : α → β) {xs : List α}
    (distinct : xs.Nodup) (inj : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a=b) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp distinct
    rw [List.map_cons,List.nodup_cons]
    constructor
    · intro h
      obtain ⟨b,hb,hba⟩ := List.mem_map.mp h
      have equal : b=a := inj b (by simp [hb]) a (by simp) hba
      exact fresh (equal ▸ hb)
    · exact ih tail (fun x hx y hy => inj x (by simp [hx]) y (by simp [hy]))

theorem carried {d e : Diagram} (vd : Valid d) (ve : Valid e) (se : Same d e)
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
  obtain ⟨t,ht⟩ := vd.2
  obtain ⟨u,hu⟩ := ve.2
  have turn {a b : Nat} (old : KamuiKnot.Sphere.faceNext (diagram d) a = some b) :
      KamuiKnot.Sphere.faceNext (diagram e) (M a) = some (M b) := by
    have cap := port_bound old
    let A : KT84.Ports.Port d := ⟨a,cap⟩
    have mate : KT84.Reverse.J d a < 2*(diagram d).visits.length := by
      simpa [diagram] using KT84.Ports.j_bound A
    have rot := KamuiKnot.Sphere.LabelRotation.conjugate (KamuiKnot.Sphere.check_sound _ _ ht).1
      (KamuiKnot.Sphere.check_sound _ _ hu).1 (injective _ _) reg mate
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

theorem all_third (d y : Diagram) (step : KT84.Guarded.relation.third d y) :
    ∃ p q r : Nat, triangle d p q r = true ∧ Same (output d p q r) y := by
  obtain ⟨vd,_,way⟩ := step
  have forward := way.elim id reverse_direct
  obtain ⟨x,p,q,r,vx,dx,tri,_,dst⟩ := forward
  obtain ⟨a,b,c,ok,outputs⟩ := carried vx vd (KT84.Equivalence.same_sym dx) tri
  exact ⟨a,b,c,ok,KT84.Equivalence.same_trans (KT84.Equivalence.same_sym outputs) dst⟩

#print axioms carried
#print axioms all_third
end KT84.TriangleCarry
namespace KT84.TwoExamined
open H7.Raw H7.Raw.Local KT84.Guarded KT84.Slice06 KT84.Kernel
open KT84.Side07 KT84.Equivalence KT84.Bind13

/-- A single forward scan at a fixed valid representative covers both
    orientations and every source in its decorated-word orbit. -/
theorem scan_all {d x y : Diagram} {candidates : List Diagram}
    (vd : KT84.Surface.Valid d) (same : Same x d) (closed : scan d candidates = true)
    (h : relation.third x y) : ∃ z ∈ candidates, Same z y := by
  obtain ⟨p,q,r,old,target⟩ := KT84.TriangleCarry.all_third x y h
  obtain ⟨a,b,c,checked,maps⟩ := KT84.TriangleCarry.carried h.1 vd same old
  exact ⟨output d a b c,sound closed checked,same_trans (same_sym maps) target⟩

theorem local_examined {d : Diagram} (which : d = seamHigh ∨ d = landing) :
    Examined relation (kept localRows) d := by
  constructor
  · intro y edge
    rcases which with rfl | rfl
    · exact KT84.Bottom09.all_lower (.inl (same_refl _)) edge
    · exact KT84.Bottom09.all_lower (.inr (same_refl _)) edge
  · intro y edge
    obtain ⟨p,q,r,ok,eq⟩ := KT84.TriangleCarry.all_third d y edge
    have best : topOK localRows (output d p q r) := by
      rcases which with rfl|rfl
      · exact from_seam _ _ _ ok
      · exact from_landing _ _ _ ok
    obtain ⟨_,n,z,drop,k⟩ := best
    exact .inr ⟨eq.2.symm.trans n,z,⟨edge.2.1,drop.2.1,down_orbit eq (same_refl _) drop.2.2⟩,k⟩

theorem actual_seam : Examined relation (kept localRows) seamHigh := local_examined (.inl rfl)
theorem actual_landing : Examined relation (kept localRows) landing := local_examined (.inr rfl)

theorem orbit_examined {x : Diagram} (which : Same seamHigh x ∨ Same landing x) :
    Examined relation (kept localRows) x := by
  constructor
  · exact fun _ edge => KT84.Bottom09.all_lower which edge
  · intro y edge
    obtain ⟨p,q,r,ok,eq⟩ := KT84.TriangleCarry.all_third x y edge
    have finish {d : Diagram} (same : Same d x) (vd : KT84.Surface.Valid d)
        (lookup : ∀ a b c, triangle d a b c = true → topOK localRows (output d a b c)) :
        crossings y = 87 ∧ ∃ z, relation.lower y z ∧ kept localRows z := by
      obtain ⟨a,b,c,tri,out⟩ := KT84.TriangleCarry.carried edge.1 vd (same_sym same) ok
      obtain ⟨_,rank,z,drop,k⟩ := lookup a b c tri
      have dst := same_trans (same_sym out) eq
      exact ⟨dst.2.symm.trans rank,z,⟨edge.2.1,drop.2.1,down_orbit dst (same_refl _) drop.2.2⟩,k⟩
    exact .inr (which.elim (fun h => finish h KT84.Piece04.v_seamHigh from_seam)
      (fun h => finish h KT84.Piece04.v_landing from_landing))

theorem bound_examined {rows : List Cell} (checked : bound rows = true) {d : Diagram}
    (which : d = seamHigh ∨ d = landing) : Examined relation (kept rows) d :=
  examined_at checked which (KT84.TriangleCarry.all_third d)

#print axioms scan_all
#print axioms orbit_examined
#print axioms actual_seam
#print axioms actual_landing
#print axioms bound_examined
end KT84.TwoExamined
