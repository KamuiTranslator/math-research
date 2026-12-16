import CurlDown
import TwoSeeds

/- The type III moves of the first diagrams outside the gap family.
   A curl on a tracked row: moves away from the curl are moves of the row,
   and the moves next to the curl are listed for each gap where they can
   occur. A split curl: every one is listed, and the face table of the curl
   shows that the list is complete. -/
namespace KT84.SeedSide
open H7.Raw H7.Raw.Local KT84.StartDown KT84.Guarded KT84.Surface KT84.Height87
open KT84.Equivalence (same_sym same_trans)
open KT84.Peel (mark labelsOK)
open KT84.CutMark (cut)
open KT84.Kernel (triangle output flip3 same_refl)
open KT84.FixedInsert (two)
open KT84.GapErase (Family)
open KT84.Residual (Core K)
open KT84.Births (Seed)
open KT84.OneStep (Born Top)
open KT84.RootCurl (Curl85)
open KT84.LensAtMark (old)
open KT84.ShadowBigon (Shadow)
open KT84.ProjectIII (Interior)
open KT84.Cap86Join (SideClosed)
open KT84.Tops (Peak Reach Site land domain_parts mark_signs mark_labels cut_labels up_same)
open KT84.Ports29 (lr15 col row)
open KamuiKnot.Sphere (FaceTable)
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

theorem has_iff {l : List Nat} {a : Nat} : l.contains a=true ↔ a∈l := by
  first
    | exact List.contains_iff_mem
    | simp

/-- Every type III move out of the orbit of d lands where it should. -/
def Lands (table : List Row) (peaks : List Peak) (d : Diagram) : Prop :=
  ∀ {x y : Diagram}, Same d x → relation.third x y → Born table y ∨ Top (peaks.map Peak.val) y

theorem lands {table : List Row} {peaks : List Peak} {d : Diagram} {sites : List Site} (reg : domain d=true)
    (ok : KT84.Tops.sideCheck d sites=true) (known : ∀ s∈sites, Reach table peaks s.dest) : Lands table peaks d := by
  intro x y eq move
  unfold KT84.Tops.sideCheck at ok
  rw [Bool.and_eq_true] at ok
  have vd : Valid d :=
    KT84.Representative.valid move.1 (same_sym eq) (domain_parts reg).1 (domain_parts reg).2
  obtain ⟨e,mem,hit⟩ := KT84.RowScan.third vd (same_sym eq) ok.1 move
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp mem
  have one := List.all_eq_true.mp ok.2 s hs
  unfold Site.accepted at one
  rw [Bool.and_eq_true] at one
  exact land (known s hs) (same_trans (KT84.WordReceipt.same (of_decide_eq_true one.1) one.2) hit) move.2.1

/- The gaps where a triangle can use the curl: the two neighbours of the
   gap meet once more elsewhere. Names only. -/
def meets (x y : Nat) : Nat → List Nat → Bool
  | _, [] => false
  | p, c::t => (p==x && c==y) || (p==y && c==x) || meets x y c t

def shadowAt (ns : List Nat) (k : Nat) : Bool :=
  match ns.drop k++ns.take k with
  | [] => false
  | b::t => match t.getLast? with
    | none => false
    | some a => !(a==b) && meets a b b t

theorem meets_true {x y : Nat} {j : Arc} {t : Word} : ∀ {p : Visit}, j∈trail p t →
    ((j.1.name=x ∧ j.2.name=y) ∨ (j.1.name=y ∧ j.2.name=x)) → meets x y p.name (t.map Visit.name)=true := by
  induction t with
  | nil =>
    intro p h
    have h' : j∈([] : List Arc) := h
    exact (List.not_mem_nil h').elim
  | cons c t ih =>
    intro p h names
    have h' : j∈(p,c)::trail c t := h
    change ((p.name==x && c.name==y) || (p.name==y && c.name==x) || meets x y c.name (t.map Visit.name))=true
    rcases List.mem_cons.mp h' with e|m
    · subst e
      rcases names with ⟨a,b⟩|⟨a,b⟩
      · have a' : p.name=x := a
        have b' : c.name=y := b
        simp [a',b']
      · have a' : p.name=y := a
        have b' : c.name=x := b
        simp [a',b']
    · rw [ih m names,Bool.or_true]

theorem shadow_found {ns : List Nat} {k : Nat} {a b : Visit} {w : Word}
    (word : ns.drop k++ns.take k=(old a b w).map Visit.name) (shadow : Shadow a b w) : shadowAt ns k=true := by
  obtain ⟨ne,j,mem,ends⟩ := shadow
  have form : ns.drop k++ns.take k=b.name::(w.map Visit.name++[a.name]) := by
    rw [word]
    simp [old]
  have hit := meets_true (x:=a.name) (y:=b.name) (t:=w++[a]) (p:=b) mem ends
  have hit' : meets a.name b.name b.name (w.map Visit.name++[a.name])=true := by
    rw [List.map_append] at hit
    exact hit
  have last : (w.map Visit.name++[a.name]).getLast?=some a.name := by simp
  unfold shadowAt
  rw [form]
  change (match (w.map Visit.name++[a.name]).getLast? with
    | none => false
    | some q => !(q==b.name) && meets q b.name b.name (w.map Visit.name++[a.name]))=true
  rw [last]
  change (!(a.name==b.name) && meets a.name b.name b.name (w.map Visit.name++[a.name]))=true
  rw [hit']
  simp [ne]

/-- The listed moves next to one curl on d. -/
def edgeCheck (d : Diagram) (s h : Bool) (sites : List Site) : Bool :=
  KT84.TwoSeeds.scan d s h (sites.map (fun e => flip3 (mark d s h) e.a e.b e.c)) &&
    sites.all (Site.accepted (mark d s h))

def Edge (table : List Row) (peaks : List Peak) (d : Diagram) (s h : Bool) : Prop :=
  ∃ ys, KT84.TwoSeeds.scan d s h ys=true ∧ ∀ o∈ys, ∃ dest, Reach table peaks dest ∧ Same dest o

theorem edge {table : List Row} {peaks : List Peak} {d : Diagram} {s h : Bool} {sites : List Site}
    (ok : edgeCheck d s h sites=true) (known : ∀ e∈sites, Reach table peaks e.dest) :
    Edge table peaks d s h := by
  unfold edgeCheck at ok
  rw [Bool.and_eq_true] at ok
  refine ⟨_,ok.1,?_⟩
  intro o ho
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp ho
  have one := List.all_eq_true.mp ok.2 e he
  unfold Site.accepted at one
  rw [Bool.and_eq_true] at one
  exact ⟨e.dest,known e he,KT84.WordReceipt.same (of_decide_eq_true one.1) one.2⟩

/-- All gaps of a row where the curl can take part in a move. -/
def Fringe (table : List Row) (peaks : List Peak) (d : Diagram) : Prop :=
  ∀ k, k≤d.visits.length → ∀ (a b : Visit) (w : Word), decode (cut d k)=old a b w → Shadow a b w →
    ∀ s h, Edge table peaks (cut d k) s h

def gapCheck (d : Diagram) (ns gaps : List Nat) : Bool :=
  decide (ns=d.visits.map Int.natAbs) &&
    (List.range (d.visits.length+1)).all (fun k => !(shadowAt ns k) || gaps.contains k)

theorem fringe {table : List Row} {peaks : List Peak} {d : Diagram} {ns gaps : List Nat}
    (ok : gapCheck d ns gaps=true) (known : ∀ k∈gaps, ∀ s h, Edge table peaks (cut d k) s h) :
    Fringe table peaks d := by
  unfold gapCheck at ok
  rw [Bool.and_eq_true] at ok
  have names : ns=d.visits.map Int.natAbs := of_decide_eq_true ok.1
  intro k cap a b w word shadow s h
  have one := List.all_eq_true.mp ok.2 k (List.mem_range.mpr (by omega))
  have turn : ns.drop k++ns.take k=(decode (cut d k)).map Visit.name := by
    have each : ∀ l : List Int, (l.map (KT84.Peel.visit d.hands)).map Visit.name=l.map Int.natAbs := by
      intro l
      rw [List.map_map]
      first
        | done
        | rfl
    have shape : (decode (cut d k)).map Visit.name=(d.visits.drop k++d.visits.take k).map Int.natAbs :=
      each _
    rw [shape,names,List.map_append,List.map_drop,List.map_take]
  rw [word] at turn
  have hit := shadow_found turn shadow
  have one' : (!(shadowAt ns k) || gaps.contains k)=true := one
  rw [hit] at one'
  have inside : gaps.contains k=true := by simpa using one'
  exact known k (has_iff.mp inside) s h

theorem output_rank (d : Diagram) (p q r : Nat) : crossings (output d p q r)=crossings d := rfl

/-- A curl on a diagram of K is born there. -/
theorem born_mark {table : List Row} {c y : Diagram} {p h : Bool} (inside : K table c) (lab : labelsOK c)
    (size : c.visits.length=2*crossings c) (vc : Valid c) (same : Same (mark c p h) y) (vy : Valid y) :
    Born table y :=
  ⟨c,inside,vc,vy,up_same (undo (KT84.Peel.peel c p h lab size)) same⟩

theorem core_side {table : List Row} {peaks : List Peak} (rows : ∀ r∈table, SideClosed table r)
    (edges : ∀ r∈table, Fringe table peaks r.val) {c x y : Diagram} (core : Core table c)
    (up : relation.birth c x) (top : crossings x=87) (move : relation.third x y) :
    Born table y ∨ Top (peaks.map Peak.val) y := by
  obtain ⟨r,mem,eq⟩ := core
  obtain ⟨signs,labels⟩ := domain_parts r.registered
  have vr : Valid r.val := KT84.Representative.valid up.1 (same_sym eq) signs labels
  have above : crossings c=86 := eq.2.symm.trans r.rank
  cases up.2.2 with
  | @two w i g p h q src site dst =>
    have size := dst.2
    rw [addII_length] at size
    have b := src.1.2
    omega
  | @one w i p h src site dst =>
    obtain ⟨k,cap,normal⟩ := KT84.CutMark.normalize (row:=⟨r.val,vr⟩) (parent:=⟨c,up.1⟩) (high:=⟨x,up.2.1⟩)
      eq p h src dst
    have raw : KT84.LocalCarry.Data (cut r.val k) :=
      ⟨vr.1,KT84.CutMark.incidence _ _ (KT84.LocalInventory.of_valid vr)⟩
    have marked : KT84.LocalCarry.Data (mark (cut r.val k) p h) :=
      ⟨KT84.CutMark.signed vr k p h,KT84.LocalInventory.mark raw.inventory p h⟩
    obtain ⟨P,Q,U,ok,dest⟩ := KT84.LocalCarry.transfer normal marked move
    have rank : crossings (cut r.val k)=86 := r.rank
    have lab : labelsOK (cut r.val k) := cut_labels labels k
    have vd : Valid (cut r.val k) := KT84.Representative.valid vr (KT84.CutMark.same r.val k)
      (show validSigns (cut r.val k)=true from signs) lab
    have span := KT84.StoredFold.span vd (by omega)
    have inner : (Interior (cut r.val k) P ∧ Interior (cut r.val k) Q ∧ Interior (cut r.val k) U) →
        Born table y ∨ Top (peaks.map Peak.val) y := by
      intro ⟨hp,hq,hu⟩
      have tri : triangle (cut r.val k) P Q U=true := by
        rw [← KT84.ProjectIII.triangle_eq p h lab (by omega) hp hq hu]
        exact ok
      have landing : Same (mark (output (cut r.val k) P Q U) p h) y := by
        rw [← KT84.ProjectIII.output_eq p h hp hq hu]
        exact dest
      have names : labelsOK (output (cut r.val k) P Q U) := KT84.StoredFold.flip_labels lab
        (Nat.lt_of_succ_lt (KT84.ProjectIII.edge_bound hp))
        (Nat.lt_of_succ_lt (KT84.ProjectIII.edge_bound hq))
        (Nat.lt_of_succ_lt (KT84.ProjectIII.edge_bound hu))
      have rankO : crossings (output (cut r.val k) P Q U)=86 := rank
      have size : (output (cut r.val k) P Q U).visits.length=2*crossings (output (cut r.val k) P Q U) := by
        have l : (output (cut r.val k) P Q U).visits.length=(cut r.val k).visits.length := by
          simp [output,flip3]
        omega
      have good : Valid (mark (output (cut r.val k) P Q U) p h) :=
        KT84.Representative.valid move.2.1 (same_sym landing)
          (mark_signs (show validSigns (output (cut r.val k) P Q U)=true from signs) p h)
          (mark_labels names p h)
      have vo : Valid (output (cut r.val k) P Q U) := KT84.Uncurl.valid good names (by omega)
      have side : relation.third (cut r.val k) (output (cut r.val k) P Q U) :=
        ⟨vd,vo,.inl ⟨cut r.val k,P,Q,U,vd,same_refl _,tri,vo,same_refl _⟩⟩
      have inside : K table (output (cut r.val k) P Q U) := by
        rcases rows r mem _ _ (KT84.CutMark.same r.val k) side with twice|old'
        · exact .inl ⟨vo,KT84.GapBirth.of_double twice,by omega⟩
        · exact .inr ⟨vo,old'⟩
      exact .inl (born_mark inside names size vo landing move.2.1)
    have enough : 2≤(decode (cut r.val k)).length := by
      simp only [decode,List.length_map]
      omega
    obtain ⟨A,B,rest,source⟩ := KT84.AllKinkDown.ends enough
    rcases KT84.NormalSide.alternative raw p h source ok with a|shadow
    · exact inner a
    · obtain ⟨ys,scan,reach⟩ := edges r mem k cap A B rest source shadow p h
      rcases KT84.TwoSeeds.sound raw scan ok with a|hit
      · exact inner a
      · obtain ⟨z,good,same⟩ := reach _ hit
        exact land good (same_trans same dest) move.2.1

/- The split curls. Gap 169 is the inside of the loop. -/
abbrev Key := Nat × Bool × Bool × Bool
def curl (k : Nat) (s t : Bool) : Diagram := mark (cut d84 k) s t
def splitAt (k : Nat) (s t : Bool) (q : Key) : Diagram := two (curl k s t) q.1 169 q.2.1 q.2.2.1 q.2.2.2

def bits : List Bool := [false,true]
theorem bits_all (b : Bool) : b∈bits := by cases b <;> simp [bits]

def coverAt (T : FaceTable) (keys : List Key) (p h r : Bool) : Bool :=
  T.all (fun w => !(w.contains (row 170 0 169 p h)) ||
    (List.range 169).all (fun i => !(w.contains (col 170 i 169 p h r)) || decide ((i,p,h,r)∈keys))) &&
  (r || T.all (fun w => !(w.contains (col 170 169 169 p h r)) || !(w.contains (row 170 169 169 p h))))

def cover (T : FaceTable) (keys : List Key) : Bool :=
  bits.all (fun p => bits.all (fun h => bits.all (fun r => coverAt T keys p h r)))

/-- What has to be supplied for one curl of the root. -/
structure Curls (table : List Row) (peaks : List Peak) (k : Nat) (s t : Bool) : Prop where
  faces : ∃ T, KamuiKnot.Sphere.check (diagram (curl k s t)) T=true ∧
    ∃ keys, cover T keys=true ∧ ∀ q∈keys, Lands table peaks (splitAt k s t q)

theorem small_cut (k : Nat) : ∃ j, j<168 ∧ cut d84 k=cut d84 j := by
  by_cases low : k<168
  · exact ⟨k,low,rfl⟩
  · refine ⟨0,by omega,?_⟩
    have len : d84.visits.length=168 := rfl
    have big : d84.visits.length≤k := by omega
    simp [cut,List.take_of_length_le big,List.drop_eq_nil_of_le big]

/-- The two outcomes of CurlDown.classify, with the split curl given by its
    place in the menu. -/
theorem classify {table : List Row} (wide : KT84.Wide.RootWide table) {c x : Diagram} (one : Curl85 c)
    (up : relation.birth c x) (top : crossings x=87) (out : ¬Family x) :
    (∃ a, Core table a ∧ relation.birth a x) ∨
    ∃ (k : Nat) (s t : Bool) (i : Nat) (p h r : Bool), k<168 ∧ i≤169 ∧ (i=169 → r=false) ∧ Valid (curl k s t) ∧
      View x (addII (decode (curl k s t)) (crossings (curl k s t)) i (169-i) p h r) := by
  obtain ⟨k0,s,t,eq0⟩ := one
  obtain ⟨k,low,move⟩ := small_cut k0
  have eq : Same c (mark (cut d84 k) s t) := by
    rw [← move]
    exact eq0
  have root : Valid (cut d84 k) := KT84.Representative.valid valid_start (KT84.CutMark.same d84 k)
    (show validSigns (cut d84 k)=true from valid_start.1) (KT84.CutMark.valid_labels valid_start k)
  have n : crossings (cut d84 k)=84 := rfl
  have good := KT84.Recurl.valid root (by omega) s t
  have rank : crossings (mark (cut d84 k) s t)=85 := by
    have e := KT84.Tops.mark_rank (cut d84 k) s t
    omega
  have lab : labelsOK (cut d84 k) := KT84.CutMark.valid_labels valid_start k
  obtain ⟨R,hR⟩ : ∃ R, R=decode (cut d84 k) := ⟨_,rfl⟩
  have word : decode (mark (cut d84 k) s t)=R++loopPair 85 s t := by
    rw [hR]
    have e := KT84.Peel.decode_mark (cut d84 k) s t lab
    rw [n] at e
    exact e
  have width : R.length=168 := by
    rw [hR]
    exact KT84.RootCurl.root_len k
  have bound : ∀ v∈R, v.name≤84 := by
    intro v hv
    rw [hR] at hv
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hv
    exact (lab z hz).2
  have base : View d84 R := ⟨by rw [hR]; exact (KT84.CutMark.same d84 k).1,by
    have c : crossings d84=84 := rfl
    omega⟩
  let row' : Cell := ⟨mark (cut d84 k) s t,good⟩
  let high : Cell := ⟨x,up.2.1⟩
  have above : crossings c=85 := eq.2.trans rank
  cases up.2.2 with
  | @one w i p h src site dst =>
    have size := dst.2
    rw [addI_length] at size
    have b := src.1.2
    omega
  | @two w i g p h r src site dst =>
    have pos : 0<row'.val.visits.length := by
      have l := congrArg List.length word
      simp only [decode,List.length_map,List.length_append] at l
      have q : (loopPair 85 s t).length=2 := rfl
      change 0<(mark (cut d84 k) s t).visits.length
      omega
    obtain ⟨I,J,P,H,Q,le,lt,view⟩ := KT84.SortedMenu.all (row:=row') (parent:=⟨c,up.1⟩) (high:=high)
      (same_sym eq) pos p h r src site dst
    have lt' : J<170 := by
      have l := congrArg List.length word
      have q : (loopPair 85 s t).length=2 := rfl
      rw [List.length_append] at l
      have lt2 : J<(decode (mark (cut d84 k) s t)).length := lt
      omega
    have v1 : View x (addII (decode (mark (cut d84 k) s t)) (crossings (mark (cut d84 k) s t)) I (J-I) P H Q) :=
      view
    by_cases inside : J≤168
    · left
      rw [word,rank] at v1
      have capI : I≤R.length := by omega
      obtain ⟨a1,a2⟩ := KT84.TwoBirth.take_drop R (loopPair 85 s t) (g:=I) capI
      have capG : J-I≤(R.drop I).length := by
        rw [List.length_drop]
        omega
      obtain ⟨b1,b2⟩ := KT84.TwoBirth.take_drop (R.drop I) (loopPair 85 s t) (g:=J-I) capG
      have split : addII (R++loopPair 85 s t) 85 I (J-I) P H Q=
          (R.take I++pair 86 87 P H (!H)++(R.drop I).take (J-I)++mates 86 87 P H (!H) Q++
            (R.drop I).drop (J-I))++loopPair 85 s t := by
        change (R++loopPair 85 s t).take I++pair 86 87 P H (!H)++((R++loopPair 85 s t).drop I).take (J-I)++
          mates 86 87 P H (!H) Q++((R++loopPair 85 s t).drop I).drop (J-I)=_
        rw [a1,a2,b1,b2]
        simp only [List.append_assoc]
      rw [split] at v1
      exact KT84.CurlDown.whole wide (x:=high) base bound rfl rfl rfl le inside top out
        (KT84.CoreDown.view_orbit (Orbit.cut _ _) v1)
    · right
      have atJ : J=169 := by omega
      subst atJ
      refine ⟨k,s,t,I,P,H,Q,low,le,?_,good,v1⟩
      intro atI
      cases Q with
      | false => rfl
      | true =>
        have fam : Family (mark (cut d84 k) s t) := KT84.GapBirth.of_curl ⟨k,s,t,same_refl _⟩
        have b : Base (mark (cut d84 k) s t) (decode (mark (cut d84 k) s t)) := by
          refine ⟨⟨.refl _,?_⟩,?_⟩
          · have l := congrArg List.length word
            have q : (loopPair 85 s t).length=2 := rfl
            rw [List.length_append] at l
            omega
          · intro v hv
            obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hv
            exact (KT84.Inventory.labels good z hz).2
        have zero : 169-I=0 := by omega
        rw [zero] at v1
        have capI : I≤(decode (mark (cut d84 k) s t)).length := by
          have l := congrArg List.length word
          have q : (loopPair 85 s t).length=2 := rfl
          rw [List.length_append] at l
          omega
        exact (out (KT84.Wide.rii fam b capI v1)).elim

theorem covered {T : FaceTable} {keys : List Key} (ok : cover T keys=true) {i : Nat} {p h r : Bool}
    (cap : i≤169) (last : i=169 → r=false) {w : List Nat} (mem : w∈T)
    (one : col 170 i 169 p h r∈w) (other : row 170 i 169 p h∈w) : (i,p,h,r)∈keys := by
  have a := List.all_eq_true.mp ok p (bits_all p)
  have b := List.all_eq_true.mp a h (bits_all h)
  have c : coverAt T keys p h r=true := List.all_eq_true.mp b r (bits_all r)
  unfold coverAt at c
  rw [Bool.and_eq_true] at c
  by_cases atEnd : i=169
  · have rf := last atEnd
    subst rf
    subst atEnd
    have second := c.2
    rw [Bool.false_or] at second
    have test : (!(w.contains (col 170 169 169 p h false)) || !(w.contains (row 170 169 169 p h)))=true :=
      List.all_eq_true.mp second w mem
    have x : w.contains (col 170 169 169 p h false)=true := has_iff.mpr one
    have y : w.contains (row 170 169 169 p h)=true := has_iff.mpr other
    rw [x,y] at test
    simp at test
  · have same : row 170 i 169 p h=row 170 0 169 p h := by
      unfold row
      rw [if_neg atEnd,if_neg (show ¬(0 : Nat)=169 by omega)]
    rw [same] at other
    have test : (!(w.contains (row 170 0 169 p h)) ||
        (List.range 169).all (fun i => !(w.contains (col 170 i 169 p h r)) || decide ((i,p,h,r)∈keys)))=true :=
      List.all_eq_true.mp c.1 w mem
    have y : w.contains (row 170 0 169 p h)=true := has_iff.mpr other
    rw [y,Bool.not_true,Bool.false_or] at test
    have final : (!(w.contains (col 170 i 169 p h r)) || decide ((i,p,h,r)∈keys))=true :=
      List.all_eq_true.mp test i (List.mem_range.mpr (by omega))
    have x : w.contains (col 170 i 169 p h r)=true := has_iff.mpr one
    rw [x,Bool.not_true,Bool.false_or] at final
    exact of_decide_eq_true final

theorem split_side {table : List Row} {peaks : List Peak} {k : Nat} {s t : Bool} (data : Curls table peaks k s t)
    {i : Nat} {p h r : Bool} (cap : i≤169) (last : i=169 → r=false) (good : Valid (curl k s t)) {x y : Diagram}
    (vx : Valid x) (view : View x (addII (decode (curl k s t)) (crossings (curl k s t)) i (169-i) p h r))
    (move : relation.third x y) : Born table y ∨ Top (peaks.map Peak.val) y := by
  obtain ⟨T,table',keys,ok,all⟩ := data.faces
  have rank : crossings (curl k s t)=85 := by
    have e := KT84.Tops.mark_rank (cut d84 k) s t
    have n : crossings (cut d84 k)=84 := rfl
    have u : crossings (curl k s t)=crossings (mark (cut d84 k) s t) := rfl
    omega
  have size : (curl k s t).visits.length=170 := by
    have e := KT84.StoredFold.span good (by omega)
    omega
  have gate := KT84.Select30.required (d:=⟨curl k s t,good⟩) (high:=⟨x,vx⟩) table'
    (show 0<crossings (curl k s t) by omega) cap (show 169<(curl k s t).visits.length by omega) view
  have gate' : KT84.Select30.Gate T 170 i 169 p h r := by
    have g : KT84.Select30.Gate T (curl k s t).visits.length i 169 p h r := gate
    rw [size] at g
    exact g
  have key : (i,p,h,r)∈keys := by
    rcases gate' with ⟨a,b⟩|⟨w,mem,one,other⟩
    · have c := last a
      rw [b] at c
      cases c
    · exact covered ok cap last mem one other
  have same := KT84.RawCandidates.same (row:=⟨curl k s t,good⟩) (high:=⟨x,vx⟩) cap p h r view
  exact all _ key (same_sym same) move

/-- The premise seedSide of CurlDown.first_drop. -/
theorem seed_side {table : List Row} {peaks : List Peak} (wide : KT84.Wide.RootWide table)
    (rows : ∀ r∈table, SideClosed table r) (edges : ∀ r∈table, Fringe table peaks r.val)
    (curls : ∀ k, k<168 → ∀ s t, Curls table peaks k s t) {x y : Diagram} (seed : Seed table x)
    (move : relation.third x y) : Born table y ∨ Top (peaks.map Peak.val) y := by
  cases seed with
  | curl one up top out =>
    rcases classify wide one up top out with ⟨c,core,birth⟩|⟨k,s,t,i,p,h,r,low,cap,last,good,view⟩
    · exact core_side rows edges core birth top move
    · exact split_side (curls k low s t) cap last good move.1 view move
  | core old' up top _ => exact core_side rows edges old' up top move

/-- The bound 88. Every premise is a finite list of checks. -/
theorem first_drop {table : List Row} {peaks : List Peak} (root : KT84.Wide.RootWide table)
    (down : ∀ r∈table, KT84.MarkedDown.Adequate KT84.CurlRows.rows (decode r.val))
    (rows : ∀ r∈table, SideClosed table r) (tops : ∀ r∈peaks, KT84.Tops.Closed table peaks r)
    (edges : ∀ r∈table, Fringe table peaks r.val) (curls : ∀ k, k<168 → ∀ s t, Curls table peaks k s t)
    {z : Diagram} {peak : Nat} (path : PeakPath relation.move crossings d84 z peak) (below : crossings z≤83) :
    88≤peak :=
  KT84.CurlDown.first_drop root down rows tops (fun seed move => seed_side root rows edges curls seed move) path below

#print axioms lands
#print axioms edge
#print axioms fringe
#print axioms core_side
#print axioms classify
#print axioms covered
#print axioms split_side
#print axioms seed_side
#print axioms first_drop
end KT84.SeedSide
