import Wide
import RowScan
import Recurl

/- The interface for the listed 87 crossing diagrams. Each one gets two
   word checks: no deletion starts there, and every type III landing is
   listed or is one birth above the lower set. -/
namespace KT84.Tops
open H7.Raw H7.Raw.Local KT84.Guarded KT84.Surface KT84.Height87
open KT84.StartDown KT84.Equivalence
open KT84.Peel (mark labelsOK tag)
open KT84.CutMark (cut)
open KT84.Kernel (flip3 same_refl)
open KT84.FixedInsert (two)
open KT84.Cap86Join (SideClosed)
open KT84.Births (Seed)
open KT84.Residual (K)
open KT84.OneStep (Born Top)
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

structure Peak where
  val : Diagram
  rank : crossings val=87
  registered : domain val=true

theorem domain_parts {d : Diagram} (ok : domain d=true) : validSigns d=true ∧ labelsOK d := by
  simp only [domain,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  exact ok

theorem peak_valid {r : Peak} {x : Diagram} (same : Same r.val x) (actual : Valid x) : Valid r.val :=
  KT84.Representative.valid actual (same_sym same) (domain_parts r.registered).1 (domain_parts r.registered).2

/- No deletion: no neighbouring equal names, and no pair of names that is
   adjacent on an over strand and on an under strand. -/
def upper (e : Arc) : Bool := e.1.over && e.2.over
def lower (e : Arc) : Bool := !e.1.over && !e.2.over
def twin (e j : Arc) : Bool :=
  (e.1.name==j.1.name && e.2.name==j.2.name) || (e.1.name==j.2.name && e.2.name==j.1.name)
def quietRing (r : List Arc) : Bool :=
  r.all (fun e => !(e.1.name==e.2.name)) &&
    (r.filter upper).all (fun e => (r.filter lower).all (fun j => !(twin e j)))
def quiet (d : Diagram) : Bool := quietRing (ring (decode d))

theorem twin_true {e j : Arc} (h : (e.1.name=j.1.name ∧ e.2.name=j.2.name) ∨
    (e.1.name=j.2.name ∧ e.2.name=j.1.name)) : twin e j=true := by
  unfold twin
  rcases h with ⟨a,b⟩|⟨a,b⟩ <;> simp [a,b]

theorem quiet_sound {r : List Arc} (ok : quietRing r=true) :
    ∀ e∈r, ¬(kink e ∨ ∃ j∈r, lens e j) := by
  unfold quietRing at ok
  rw [Bool.and_eq_true] at ok
  obtain ⟨single,double⟩ := ok
  have clash : ∀ e∈r, ∀ j∈r, upper e=true → lower j=true → twin e j=true → False := by
    intro e he j hj a b c
    have one : (r.filter lower).all (fun j => !(twin e j))=true :=
      List.all_eq_true.mp double e (List.mem_filter.mpr ⟨he,a⟩)
    have fact : (!(twin e j))=true := List.all_eq_true.mp one j (List.mem_filter.mpr ⟨hj,b⟩)
    rw [c] at fact
    simp at fact
  intro e he bad
  rcases bad with same|⟨j,hj,site⟩
  · have fact : (!(e.1.name==e.2.name))=true := List.all_eq_true.mp single e he
    have eq : e.1.name=e.2.name := same
    rw [eq] at fact
    simp at fact
  · obtain ⟨level,level',opposite,_,names⟩ := site
    cases hi : e.1.over with
    | true =>
      have a : e.2.over=true := level.symm.trans hi
      have b : j.1.over=false := by
        cases t : j.1.over with
        | false => rfl
        | true => exact (opposite (hi.trans t.symm)).elim
      have c : j.2.over=false := level'.symm.trans b
      exact clash e he j hj (by simp [upper,hi,a]) (by simp [lower,b,c]) (twin_true names)
    | false =>
      have a : e.2.over=false := level.symm.trans hi
      have b : j.1.over=true := by
        cases t : j.1.over with
        | true => rfl
        | false => exact (opposite (hi.trans t.symm)).elim
      have c : j.2.over=true := level'.symm.trans b
      refine clash j hj e he (by simp [upper,b,c]) (by simp [lower,hi,a]) (twin_true ?_)
      rcases names with ⟨p,q⟩|⟨p,q⟩
      · exact .inl ⟨p.symm,q.symm⟩
      · exact .inr ⟨q.symm,p.symm⟩

theorem no_lower {d x y : Diagram} (ok : quiet d=true) (same : Same d x) (top : crossings x=87)
    (lo : relation.lower x y) : False := by
  have empty : KT84.MarkedDown.Adequate [] (decode d) :=
    fun e he bad => (quiet_sound ok e he bad).elim
  have menu := (KT84.MarkedDown.orbit same.1).mp empty
  have strict := relation.rises _ _ (relation.undo _ _ lo)
  obtain ⟨_,a,ha,_,eq⟩ := KT84.MarkedDown.down menu (by omega) lo
  have root : a=rootCell := by simpa using ha
  have low : crossings y=84 := by
    rw [root] at eq
    exact eq.2.symm.trans rfl
  have size := up_size (relation.undo _ _ lo).2.2
  omega

theorem up_same {a d y : Diagram} (up : Up a d) (same : Same d y) : Up a y := by
  cases up with
  | one src site dst => exact .one src site (transport same.1 same.2 dst)
  | two src site dst => exact .two src site (transport same.1 same.2 dst)

theorem mark_rank (d : Diagram) (p h : Bool) : crossings (mark d p h)=crossings d+1 := by
  simp [mark,crossings]

theorem mark_signs {d : Diagram} (ok : validSigns d=true) (p h : Bool) : validSigns (mark d p h)=true := by
  cases h <;> simpa [mark,validSigns,KT84.Peel.sign] using ok

theorem mark_labels {d : Diagram} (ok : labelsOK d) (p h : Bool) : labelsOK (mark d p h) := by
  intro z hz
  change z∈d.visits++[tag (crossings d) p,tag (crossings d) (!p)] at hz
  rw [mark_rank]
  rcases List.mem_append.mp hz with old|new
  · have b := ok z old
    omega
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at new
    rcases new with e|e <;> rw [e,KT84.Peel.tag_abs] <;> omega

theorem cut_labels {d : Diagram} (ok : labelsOK d) (k : Nat) : labelsOK (cut d k) := by
  intro z hz
  change z∈d.visits.drop k++d.visits.take k at hz
  change 0<z.natAbs ∧ z.natAbs≤crossings d
  rcases List.mem_append.mp hz with a|a
  · exact ok z (List.mem_of_mem_drop a)
  · exact ok z (List.mem_of_mem_take a)

/-- A curl on a tracked 86 crossing row. The landing itself supplies the
    sphere check, and Uncurl hands it to the row. -/
theorem born_one {table : List Row} {r : Row} {k : Nat} {p h : Bool} {y : Diagram} (mem : r∈table)
    (same : Same (mark (cut r.val k) p h) y) (vy : Valid y) : Born table y := by
  obtain ⟨signs,labels⟩ := domain_parts r.registered
  have lab := cut_labels labels k
  have good : Valid (mark (cut r.val k) p h) := KT84.Representative.valid vy (same_sym same)
    (mark_signs (show validSigns (cut r.val k)=true from signs) p h) (mark_labels lab p h)
  have rank : crossings (cut r.val k)=86 := r.rank
  have base := KT84.Uncurl.valid good lab (by omega)
  have size := KT84.StoredFold.span base (by omega)
  have up := undo (KT84.Peel.peel (cut r.val k) p h lab size)
  exact ⟨cut r.val k,.inr ⟨base,r,mem,KT84.CutMark.same _ _⟩,base,vy,up_same up same⟩

/-- A type II insertion on one curl over the root. -/
theorem born_two {table : List Row} {k i j : Nat} {s t p h r : Bool} {y : Diagram} (le : i≤j)
    (cap : j<170) (same : Same (two (mark (cut d84 k) s t) i j p h r) y) (vy : Valid y) :
    Born table y := by
  have root : Valid (cut d84 k) := KT84.Representative.valid valid_start (KT84.CutMark.same d84 k)
    (show validSigns (cut d84 k)=true from valid_start.1) (KT84.CutMark.valid_labels valid_start k)
  have n : crossings (cut d84 k)=84 := rfl
  have good := KT84.Recurl.valid root (by omega) s t
  have rank : crossings (mark (cut d84 k) s t)=85 := by
    have e := mark_rank (cut d84 k) s t
    omega
  have lab : labelsOK (mark (cut d84 k) s t) := KT84.Inventory.labels good
  have span := KT84.StoredFold.span good (by omega)
  have width : (decode (mark (cut d84 k) s t)).length=170 := by
    simp only [decode,List.length_map]
    omega
  have shape := KT84.FixedInsert.decoded (mark (cut d84 k) s t) le p h r lab
  have high : crossings (two (mark (cut d84 k) s t) i j p h r)=87 := by
    have e : crossings (two (mark (cut d84 k) s t) i j p h r)=crossings (mark (cut d84 k) s t)+2 := by
      simp [two,crossings]
    omega
  have bound : Bounded (decode (mark (cut d84 k) s t)) (crossings (mark (cut d84 k) s t)) := by
    intro v hv
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hv
    exact (lab z hz).2
  have src : Base (mark (cut d84 k) s t) (decode (mark (cut d84 k) s t)) := ⟨⟨.refl _,by omega⟩,bound⟩
  have dst : View (two (mark (cut d84 k) s t) i j p h r)
      (addII (decode (mark (cut d84 k) s t)) (crossings (mark (cut d84 k) s t)) i (j-i) p h r) := by
    refine ⟨?_,?_⟩
    · rw [shape]
      exact .refl _
    · rw [addII_length]
      omega
  have site : Gap (i+(j-i)) (decode (mark (cut d84 k) s t)) := Or.inr (by omega)
  have up : Up (mark (cut d84 k) s t) (two (mark (cut d84 k) s t) i j p h r) :=
    .two src site dst
  have curl : KT84.RootCurl.Curl85 (mark (cut d84 k) s t) := ⟨k,s,t,same_refl _⟩
  exact ⟨mark (cut d84 k) s t,.inl ⟨good,KT84.GapBirth.of_curl curl,by omega⟩,good,vy,up_same up same⟩

/-- Accepted reasons for one recorded landing d. -/
inductive Reach (table : List Row) (peaks : List Peak) (d : Diagram) : Prop where
  | top {r : Peak} (mem : r∈peaks) (eq : r.val=d) : Reach table peaks d
  | one {r : Row} {k : Nat} {p h : Bool} (mem : r∈table) (eq : mark (cut r.val k) p h=d) :
      Reach table peaks d
  | two {k i j : Nat} {s t p h r : Bool} (le : i≤j) (cap : j<170)
      (eq : two (mark (cut d84 k) s t) i j p h r=d) : Reach table peaks d

theorem land {table : List Row} {peaks : List Peak} {d y : Diagram} (reach : Reach table peaks d)
    (same : Same d y) (vy : Valid y) : Born table y ∨ Top (peaks.map Peak.val) y := by
  cases reach with
  | @top r mem eq =>
    subst eq
    exact .inr ⟨r.val,List.mem_map.mpr ⟨r,mem,rfl⟩,same⟩
  | one mem eq =>
    subst eq
    exact .inl (born_one mem same vy)
  | two le cap eq =>
    subst eq
    exact .inl (born_two le cap same vy)

structure Site where
  a : Nat
  b : Nat
  c : Nat
  cut : Nat
  dest : Diagram

def Site.edges (s : Site) : Nat × Nat × Nat := (s.a,s.b,s.c)
def Site.accepted (d : Diagram) (s : Site) : Bool :=
  decide (crossings s.dest=crossings (flip3 d s.a s.b s.c)) &&
    KT84.WordReceipt.check s.dest (decode (flip3 d s.a s.b s.c)) s.cut
def sideCheck (d : Diagram) (sites : List Site) : Bool :=
  KT84.RowScan.check d (sites.map Site.edges) && sites.all (Site.accepted d)

/-- What each listed diagram has to supply. -/
structure Closed (table : List Row) (peaks : List Peak) (r : Peak) : Prop where
  down : quiet r.val=true
  side : ∀ {x y : Diagram}, Same r.val x → relation.third x y →
    Born table y ∨ Top (peaks.map Peak.val) y

theorem closed {table : List Row} {peaks : List Peak} {r : Peak} {sites : List Site}
    (down : quiet r.val=true) (ok : sideCheck r.val sites=true)
    (known : ∀ s∈sites, Reach table peaks s.dest) : Closed table peaks r := by
  refine ⟨down,?_⟩
  intro x y eq move
  unfold sideCheck at ok
  rw [Bool.and_eq_true] at ok
  obtain ⟨e,mem,hit⟩ := KT84.RowScan.third (peak_valid eq move.1) (same_sym eq) ok.1 move
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp mem
  have one := List.all_eq_true.mp ok.2 s hs
  unfold Site.accepted at one
  rw [Bool.and_eq_true] at one
  exact land (known s hs) (same_trans (KT84.WordReceipt.same (of_decide_eq_true one.1) one.2) hit) move.2.1

/-- The bound 88 once the listed diagrams are closed. The root, row and
    two seed premises remain as hypotheses. -/
theorem first_drop {table : List Row} {peaks : List Peak} (root : KT84.Wide.RootWide table)
    (down : ∀ r∈table, KT84.MarkedDown.Adequate KT84.CurlRows.rows (decode r.val))
    (rows : ∀ r∈table, SideClosed table r) (tops : ∀ r∈peaks, Closed table peaks r)
    (seedDown : ∀ {x y : Diagram}, Seed table x → relation.lower x y → K table y)
    (seedSide : ∀ {x y : Diagram}, Seed table x → relation.third x y →
      Born table y ∨ Top (peaks.map Peak.val) y)
    {z : Diagram} {peak : Nat} (path : PeakPath relation.move crossings d84 z peak) (below : crossings z≤83) :
    88≤peak := by
  refine KT84.Wide.first_drop (tops:=peaks.map Peak.val) root down rows seedDown seedSide ?_ ?_ path below
  · intro x y inside lo
    obtain ⟨d,mem,same⟩ := inside
    obtain ⟨r,hr,e⟩ := List.mem_map.mp mem
    rw [← e] at same
    exact (no_lower (tops r hr).down same (same.2.symm.trans r.rank) lo).elim
  · intro x y inside move
    obtain ⟨d,mem,same⟩ := inside
    obtain ⟨r,hr,e⟩ := List.mem_map.mp mem
    rw [← e] at same
    exact (tops r hr).side same move

#print axioms quiet_sound
#print axioms no_lower
#print axioms born_one
#print axioms born_two
#print axioms closed
#print axioms first_drop
end KT84.Tops
