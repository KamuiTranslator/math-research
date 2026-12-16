import LocalCarry
import CutMark
import MarkedSide
import Reuse86

namespace KT84.NormalSide
open H7.Raw H7.Raw.Local KT84.Surface KT84.Kernel KT84.Ports KT84.InverseFamily
open KT84.FaceLabels (label label_at slot_pairs pair endpoints)
open KT84.ShadowEdges (arc names actual_arc)
open KT84.UndoSwap (port_bound)
open KamuiKnot.Sphere.LabelRotation (R hits_witness)
open KT84.Peel (mark)
open KT84.Guarded
open KT84.StartDown (ring)
open KT84.ProjectIII (Interior)
open KT84.LensAtMark (old hi touches)
open KT84.ShadowBigon (Shadow if_corner)
open KT84.MarkedSide (outer_touches)
theorem corner {d : Diagram} (occ : KT84.LocalInventory.Occurs (diagram d)) {p q : Nat}
    (step : KamuiKnot.Sphere.faceNext (diagram d) p = some q) :
    label d (KT84.Reverse.J d p / 2) = label d (q/2) ∧ KT84.Reverse.J d p / 2 ≠ q/2 := by
  have cap := port_bound step
  let P : Port d := ⟨p,cap⟩
  let k := KT84.Reverse.J d p
  have bound : k < 2*(diagram d).visits.length := by simpa [diagram,k] using j_bound P
  have idx : k/2 < (diagram d).visits.length := by omega
  let v := (diagram d).visits[k/2]'idx
  have atK : (diagram d).visits[k/2]? = some v := List.getElem?_eq_getElem idx
  have vr := occ.labels _ (List.mem_of_getElem? atK)
  have cwidx : v.label-1 < (diagram d).cw.length := by omega
  have cw : (diagram d).cw[v.label-1]? = some (diagram d).cw[v.label-1] := List.getElem?_eq_getElem cwidx
  have up := occ.once v (List.mem_of_getElem? atK) true
  have dn := occ.once v (List.mem_of_getElem? atK) false
  obtain ⟨o,atO⟩ := hits_witness (by omega : 0 < segOccurrences (segVisitMatches v.label true) (diagram d).visits)
  obtain ⟨u,atU⟩ := hits_witness (by omega : 0 < segOccurrences (segVisitMatches v.label false) (diagram d).visits)
  have different : o ≠ u := by
    rintro rfl
    rw [atO] at atU
    exact Bool.noConfusion (congrArg KamuiKnot.Sphere.Visit.over (Option.some.inj atU))
  rw [face_rule d p cap] at step
  change R (diagram d) k = some q at step
  rw [KT84.LocalInventory.read (p := k) occ atK cw atO atU] at step
  change label d (k/2) = label d (q/2) ∧ k/2 ≠ q/2
  rcases slot_pairs step with ⟨i,j⟩|⟨i,j⟩
  · exact ⟨(label_at atK).trans (j.symm ▸ (label_at atU).symm),by omega⟩
  · exact ⟨(label_at atK).trans (j.symm ▸ (label_at atO).symm),by omega⟩

theorem edge_pair {d : Diagram} (v : KT84.LocalInventory.Occurs (diagram d)) {p q : Nat}
    (h : KamuiKnot.Sphere.faceNext (diagram d) p = some q) :
    pair (endpoints d p) (label d (p/2)) (label d (q/2)) := by
  let P : Port d := ⟨p,port_bound h⟩
  have he : label d ((j P).val/2) = label d (q/2) := (corner v h).1
  rcases KT84.Endpoints.at_ends P with ⟨a,b⟩|⟨a,b⟩
  · exact .inl ⟨congrArg (label d) a.symm,(congrArg (label d) b.symm).trans he⟩
  · exact .inr ⟨(congrArg (label d) a.symm).trans he,congrArg (label d) b.symm⟩

theorem triangle_edges {d : Diagram} (v : KT84.LocalInventory.Occurs (diagram d)) {p q r : Nat} (ok : triangle d p q r = true) :
    ∃ a b c : Nat, [a,b,c].Nodup ∧ pair (endpoints d p) a b ∧
      pair (endpoints d q) b c ∧ pair (endpoints d r) c a := by
  simp only [triangle,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨h,dist⟩, _⟩, _⟩ := ok
  exact ⟨_,_,_,dist.2,edge_pair v h.1,edge_pair v h.2.1,edge_pair v h.2.2⟩

theorem actual_edges {d : Diagram} (vd : KT84.LocalInventory.Occurs (diagram d)) {p q r : Nat} (ok : triangle d p q r = true) :
    let x := arc d p
    let y := arc d q
    let z := arc d r
    x ∈ ring (decode d) ∧ y ∈ ring (decode d) ∧ z ∈ ring (decode d) ∧
    ∃ A B C : Nat, [A,B,C].Nodup ∧ pair (names x) A B ∧ pair (names y) B C ∧ pair (names z) C A := by
  obtain ⟨a,b,c,dist,x,y,z⟩ := triangle_edges vd ok
  simp only [triangle,Bool.and_eq_true,decide_eq_true_eq] at ok
  have cycle := ok.1.1.1
  exact ⟨actual_arc (port_bound cycle.1),actual_arc (port_bound cycle.2.1),
    actual_arc (port_bound cycle.2.2),a,b,c,dist,x,y,z⟩

theorem alternative {d : Diagram} (raw : KT84.LocalCarry.Data d) (s h : Bool) {p q r : Nat} {a b : Visit} {w : Word}
    (parent : decode d = old a b w) 
    (ok : triangle (mark d s h) p q r = true) :
    (Interior d p ∧ Interior d q ∧ Interior d r) ∨ Shadow a b w := by
  let g := mark d s h
  let m := crossings d+1
  let u : Visit := ⟨m,s,h⟩
  let t : Visit := ⟨m,!s,h⟩
  have lab : KT84.Peel.labelsOK d := fun _ hz => KT84.LocalCarry.range raw hz
  have fresh : ∀ z ∈ old a b w, z.name ≠ m := by
    intro z hz
    rw [← parent] at hz
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hz
    have bound := (lab k hk).2
    change k.natAbs ≠ crossings d+1
    omega
  have ring {A : KT84.StartDown.Arc} (mem : A ∈ KT84.StartDown.ring (decode g)) :
      A ∈ KT84.StartDown.ring (hi u t a b w) := by
    change A ∈ KT84.StartDown.ring (decode (mark d s h)) at mem
    rw [KT84.Peel.decode_mark d s h lab,parent] at mem
    exact (KT84.StartDown.cut_mem _ _ A).mp mem
  obtain ⟨hx,hy,hz,A,B,C,dist,x,y,z⟩ := actual_edges (KT84.LocalInventory.mark raw.inventory s h) ok
  have XP := ring hx
  have YP := ring hy
  have ZP := ring hz
  simp at dist
  by_cases ax : A=m
  · subst A; exact .inr (if_corner (u:=u) (v:=t) (m:=m) rfl rfl fresh XP YP ZP (by grind) (by grind) (by grind) x y z)
  by_cases bx : B=m
  · subst B; exact .inr (if_corner (u:=u) (v:=t) (m:=m) rfl rfl fresh YP ZP XP (by grind) (by grind) (by grind) y z x)
  by_cases cx : C=m
  · subst C; exact .inr (if_corner (u:=u) (v:=t) (m:=m) rfl rfl fresh ZP XP YP (by grind) (by grind) (by grind) z x y)
  have inside {P U V : Nat} (cap : P<2*g.visits.length)
      (pair : KT84.FaceLabels.pair (names (arc g P)) U V) (left : U≠m) (right : V≠m) : Interior d P := by
    by_cases yes : Interior d P
    · exact yes
    · exfalso
      have touched : touches m (arc g P) := outer_touches s h cap yes
      unfold touches at touched
      rcases pair with way|way <;> grind [names]
  simp only [triangle,Bool.and_eq_true,decide_eq_true_eq] at ok
  have cyc := ok.1.1.1
  exact .inl ⟨inside (KT84.UndoSwap.port_bound cyc.1) x ax bx,inside (KT84.UndoSwap.port_bound cyc.2.1) y bx cx,
    inside (KT84.UndoSwap.port_bound cyc.2.2) z cx ax⟩

theorem fold {rows : List Cell} {row dest : Cell} {k p q r : Nat} (s h : Bool)
    (rank : crossings row.val=86) (stored : KT84.StoredFold.StoredSide rows row.val)
    (hp : Interior (KT84.CutMark.cut row.val k) p) (hq : Interior (KT84.CutMark.cut row.val k) q)
    (hr : Interior (KT84.CutMark.cut row.val k) r)
    (ok : triangle (mark (KT84.CutMark.cut row.val k) s h) p q r=true)
    (landing : Same (output (mark (KT84.CutMark.cut row.val k) s h) p q r) dest.val) :
    crossings dest.val=87 ∧ ∃ z, relation.lower dest.val z ∧ kept rows z := by
  let d := KT84.CutMark.cut row.val k
  have idn := KT84.CutMark.same row.val k
  have raw : KT84.LocalCarry.Data d :=
    ⟨row.property.1,KT84.CutMark.incidence _ _ (KT84.LocalInventory.of_valid row.property)⟩
  have positive : 0<crossings d := by change 0<crossings row.val; omega
  have lab : KT84.Peel.labelsOK d := KT84.CutMark.valid_labels row.property k
  rw [KT84.ProjectIII.triangle_eq s h lab positive hp hq hr] at ok
  rw [KT84.ProjectIII.output_eq s h hp hq hr] at landing
  obtain ⟨a,b,c,test,eq⟩ := KT84.LocalCarry.carried raw (KT84.LocalCarry.of_valid row.property)
    (KT84.Equivalence.same_sym idn) ok
  obtain ⟨z,keptZ,addr⟩ := stored a b c test
  let low := output d p q r
  have size : low.visits.length = 2*crossings low := by
    have portLen : d.visits.length=row.val.visits.length := by simp [d,KT84.CutMark.cut]; omega
    change (output d p q r).visits.length = 2 * crossings row.val
    simp only [output,flip3,List.length_map,List.length_range,portLen]
    exact KT84.StoredFold.span row.property (by omega)
  have ranges : KT84.Peel.labelsOK low := KT84.StoredFold.flip_labels lab
    (Nat.lt_of_succ_lt (KT84.ProjectIII.edge_bound hp))
    (Nat.lt_of_succ_lt (KT84.ProjectIII.edge_bound hq))
    (Nat.lt_of_succ_lt (KT84.ProjectIII.edge_bound hr))
  have lower : relation.lower dest.val z := ⟨dest.property,keptZ.1,down_orbit landing
    (KT84.Equivalence.same_trans eq addr) (KT84.Peel.peel low s h ranges size)⟩
  have n := landing.2
  have nk : crossings (mark low s h) = crossings row.val+1 := by simp [low,output,d,mark,flip3,KT84.CutMark.cut,crossings]
  have val : crossings dest.val = crossings row.val+1 := n.symm.trans nk
  exact ⟨by omega,z,lower,keptZ⟩

/-- A residual output may be matched to a kept diagram directly, or
    via a separately guarded 87→lower witness. -/
def Route (rows : List Cell) (x : Diagram) :=
  (∃ z, kept rows z ∧ Same x z) ∨
  (crossings x=87 ∧ ∃ z, Down x z ∧ kept rows z)

theorem arrive {rows : List Cell} {x : Diagram} {y : Cell} (eq : Same x y.val) (way : Route rows x) :
    kept rows y.val ∨ (crossings y.val=87 ∧ ∃ z, relation.lower y.val z ∧ kept rows z) := by
  rcases way with ⟨z,kz,xz⟩|⟨n,z,step,kz⟩
  · exact .inl (KT84.Guarded.carry kz y.property (KT84.Equivalence.same_trans (KT84.Equivalence.same_sym xz) eq))
  · exact .inr ⟨eq.2.symm.trans n,z,⟨y.property,kz.1,down_orbit eq (same_refl _) step⟩,kz⟩

/-- Finite checks remain only for actual raw triangles at shadow gaps.
    Every variable is determined by a cut of a fixed row, two mark bits
    and valid darts of one candidate. -/
def ShadowRows (rows : List Cell) (row : Cell) := ∀ (k : Nat) (s h : Bool), k ≤ row.val.visits.length →
  ∀ a b w, decode (KT84.CutMark.cut row.val k)=old a b w → Shadow a b w →
  ∀ p q r : Nat, triangle (mark (KT84.CutMark.cut row.val k) s h) p q r=true →
    Route rows (output (mark (KT84.CutMark.cut row.val k) s h) p q r)

theorem side {rows : List Cell} {row parent high : Cell} (base : Same row.val parent.val)
    (stored : KT84.StoredFold.StoredSide rows row.val) (shadow : ShadowRows rows row)
    (rank : crossings row.val=86) {w : Word} {i : Nat} (p h : Bool)
    (bs : Base parent.val w) (birth : View high.val (addI w (crossings parent.val) i p h))
    {y : Diagram} (move : relation.third high.val y) :
    kept rows y ∨ (crossings y=87 ∧ ∃ z, relation.lower y z ∧ kept rows z) := by
  obtain ⟨k,cap,normalized⟩ := KT84.CutMark.normalize base p h bs birth
  let d := KT84.CutMark.cut row.val k
  have raw : KT84.LocalCarry.Data d := ⟨row.property.1,KT84.CutMark.incidence _ _ (KT84.LocalInventory.of_valid row.property)⟩
  have marked : KT84.LocalCarry.Data (mark d p h) := ⟨KT84.CutMark.signed row.property k p h,
    KT84.LocalInventory.mark raw.inventory p h⟩
  obtain ⟨P,Q,U,ok,dest⟩ := KT84.LocalCarry.transfer normalized marked move
  have len := orbit_length (KT84.CutMark.same row.val k).1
  have span := KT84.StoredFold.span row.property (by omega)
  have enough : 2 ≤ (decode d).length := by
    change 2 ≤ (decode (KT84.CutMark.cut row.val k)).length
    rw [← len]
    simp only [decode,List.length_map]
    omega
  obtain ⟨A,B,rest,source⟩ := KT84.AllKinkDown.ends enough
  rcases alternative raw p h source ok with ⟨a,b,c⟩|residual
  · exact .inr (fold (dest:=⟨y,move.2.1⟩) p h rank stored a b c ok dest)
  · exact arrive (y:=⟨y,move.2.1⟩) dest (shadow k p h cap A B rest source residual P Q U ok)

#print axioms alternative
#print axioms fold
#print axioms arrive
#print axioms side
end KT84.NormalSide
