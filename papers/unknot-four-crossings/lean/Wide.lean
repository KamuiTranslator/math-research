import OneStep
import RootII

namespace KT84.Wide
open H7.Raw H7.Raw.Local KT84.Guarded KT84.Surface KT84.Height87
open KT84.GapErase (Family FamilyWord)
open KT84.Cap86Join (RootClosed SideClosed upper_step)
open KT84.Excursion (AtTop)
open KT84.Residual (Core K Rest back of_inside)
open KT84.Births (Seed)
open KT84.OneStep (Born Top Out seed_born born_seed)
open KT84.RootII (Key Block into scan listed_sound)
set_option maxRecDepth 40000
set_option maxHeartbeats 40000000

/-- A reversed type II insertion at one point is a curl placed on a curl. -/
theorem nest {w : Word} {n i : Nat} (cap : i≤w.length) (p h : Bool) :
    addII w n i 0 p h true=addI (addI w n i p h) (n+1) (i+1) p (!h) := by
  obtain ⟨l,ldef⟩ : ∃ l : Word, l=w.take i := ⟨_,rfl⟩
  obtain ⟨r,rdef⟩ : ∃ r : Word, r=w.drop i := ⟨_,rfl⟩
  have len : (l++[(⟨n+1,p,h⟩ : Visit)]).length=i+1 := by
    rw [ldef]
    simp only [List.length_append,List.length_take,List.length_cons,List.length_nil]
    omega
  have first : addI w n i p h=(l++[(⟨n+1,p,h⟩ : Visit)])++((⟨n+1,!p,h⟩ : Visit)::r) := by
    unfold addI loopPair
    rw [← ldef,← rdef]
    simp
  have a : (addI w n i p h).take (i+1)=l++[(⟨n+1,p,h⟩ : Visit)] := by
    rw [first,← len,List.take_left]
  have b : (addI w n i p h).drop (i+1)=(⟨n+1,!p,h⟩ : Visit)::r := by
    rw [first,← len,List.drop_left]
  have outer : addI (addI w n i p h) (n+1) (i+1) p (!h)=
      (addI w n i p h).take (i+1)++loopPair (n+2) p (!h)++(addI w n i p h).drop (i+1) := rfl
  rw [outer,a,b]
  unfold addII mates pair loopPair
  rw [← ldef,← rdef]
  simp

theorem rii_word {w : Word} {n i : Nat} (inside : FamilyWord w) (bound : Bounded w n) (cap : i≤w.length)
    (p h : Bool) : FamilyWord (addII w n i 0 p h true) := by
  have next : Bounded (addI w n i p h) (n+1) := by
    intro v hv
    unfold addI at hv
    rcases List.mem_append.mp hv with left|right
    · rcases List.mem_append.mp left with before|new
      · have small := bound v (List.mem_of_mem_take before)
        omega
      · simp only [loopPair,List.mem_cons,List.not_mem_nil,or_false] at new
        have name : v.name=n+1 := by
          rcases new with e|e
          · have t : v.name=(⟨n+1,p,h⟩ : Visit).name := congrArg Visit.name e
            exact t
          · have t : v.name=(⟨n+1,!p,h⟩ : Visit).name := congrArg Visit.name e
            exact t
        omega
    · have small := bound v (List.mem_of_mem_drop right)
      omega
  rw [nest cap]
  exact KT84.GapBirth.ri_word (KT84.GapBirth.ri_word inside bound i p h) next (i+1) p (!h)

/-- A type II birth with both strands in the same place stays in the family. -/
theorem rii {lo hi : Diagram} {w : Word} {i : Nat} {p h : Bool} (inside : Family lo) (src : Base lo w)
    (cap : i≤w.length) (dst : View hi (addII w (crossings lo) i 0 p h true)) : Family hi :=
  (KT84.GapErase.carry dst.1).mpr (rii_word ((KT84.GapErase.carry src.1.1).mp inside) src.2 cap p h)

/-- A root birth up to 86 crossings is in the gap family or is tracked. -/
def RootWide (table : List Row) : Prop :=
  ∀ x y : Diagram, Same d84 x → relation.birth x y → crossings y≤86 → Family y ∨ Upper table y

theorem of_closed {table : List Row} (root : RootClosed table) : RootWide table := by
  intro x y base birth cap
  rcases root x y base birth cap with (same|curl)|upper
  · exact .inl (KT84.GapBirth.of_root same)
  · exact .inl (KT84.GapBirth.of_curl curl)
  · exact .inr upper

/-- Same menu scan as RootII.closed. Reversed insertions whose two gaps
    coincide need no certificate of their own. -/
theorem wide {table : List Row} {menu : List Block} (covered : scan menu=true)
    (known : ∀ b∈menu, ∀ k∈b.2, (k.1=b.1 ∧ k.2.2.2=true) ∨ Upper table (into b.1 k)) : RootWide table := by
  intro x y root birth cap
  by_cases low : crossings y≤85
  · exact .inl (KT84.GapBirth.of_curl (KT84.RootCurl.rise root birth low))
  have n : crossings x=84 := root.2.symm.trans rfl
  cases birth.2.2 with
  | @one w i p h base site high =>
    have size := high.2
    rw [addI_length] at size
    have old := base.1.2
    omega
  | @two w i g p h r base site high =>
    let yy : Cell := ⟨y,birth.2.1⟩
    obtain ⟨I,J,P,H,R,le,lt,view⟩ := KT84.SortedMenu.all (row:=rootCell) (parent:=⟨x,birth.1⟩)
      (high:=yy) root (by decide) p h r base site high
    have found : KT84.RootII.listed menu I J P H R=true := KT84.FacePairs.root (high:=yy) covered le lt view
    obtain ⟨b,mem,first,hit⟩ := listed_sound found
    rcases known b mem _ hit with ⟨same,rev⟩|good
    · have gap : J=I := Eq.trans same first
      have turn : R=true := rev
      have room : I≤(decode d84).length := by
        have top : J<168 := lt
        have size := KT84.GapFloor.root_width
        omega
      have v : View y (addII (decode d84) (crossings d84) I (J-I) P H R) := view
      rw [turn,gap,Nat.sub_self] at v
      have start : Base d84 (decode d84) := ⟨⟨.refl _,by
        have size := KT84.GapFloor.root_width
        have count : crossings d84=84 := rfl
        omega⟩,KT84.GapFirst.old_bound⟩
      exact .inl (rii KT84.GapBirth.root_family start room v)
    · rw [first] at good
      have which := KT84.RawCandidates.same (row:=rootCell) (high:=yy) le P H R view
      exact .inr (KT84.Height87.carry good (KT84.Equivalence.same_sym which))

theorem low {table : List Row} (root : RootWide table)
    (down : ∀ r∈table, KT84.MarkedDown.Adequate KT84.CurlRows.rows (decode r.val))
    (sides : ∀ r∈table, SideClosed table r)
    {x y : Diagram} (hx : K table x) (step : relation.move x y) (cap : crossings y≤86) : K table y := by
  rcases hx with ⟨vx,fam,_⟩|⟨_,core⟩
  · have floor := KT84.GapFloor.ranks vx fam
    rcases relation.casesOf _ _ step with birth|lo|side
    · by_cases base : crossings x=84
      · rcases root x y (KT84.GapFloor.root vx fam base) birth cap with stay|two|core
        · exact .inl ⟨birth.2.1,stay,cap⟩
        · exact .inl ⟨birth.2.1,KT84.GapBirth.of_double two,cap⟩
        · exact .inr ⟨birth.2.1,core⟩
      · exact .inl ⟨birth.2.1,KT84.GapBirth.rise_one fam birth (by omega),cap⟩
    · exact .inl ⟨lo.2.1,KT84.GapDown.lower fam lo,cap⟩
    · exact .inl ⟨side.2.1,KT84.GapSide.third fam side,cap⟩
  · have vy : Valid y := by
      rcases relation.casesOf _ _ step with birth|lo|side
      · exact birth.2.1
      · exact lo.2.1
      · exact side.2.1
    exact of_inside vy (upper_step (.inr core) step cap down sides)

/-- The bound 88 with the wide root premise and the single step premises
    of OneStep. None of the seven premises is proved here. -/
theorem first_drop {table : List Row} {tops : List Diagram} (root : RootWide table)
    (down : ∀ r∈table, KT84.MarkedDown.Adequate KT84.CurlRows.rows (decode r.val))
    (rows : ∀ r∈table, SideClosed table r)
    (seedDown : ∀ {x y : Diagram}, Seed table x → relation.lower x y → K table y)
    (seedSide : ∀ {x y : Diagram}, Seed table x → relation.third x y → Born table y ∨ Top tops y)
    (topDown : ∀ {x y : Diagram}, Top tops x → relation.lower x y → K table y)
    (topSide : ∀ {x y : Diagram}, Top tops x → relation.third x y → Born table y ∨ Top tops y)
    {z : Diagram} {peak : Nat} (path : PeakPath relation.move crossings d84 z peak) (below : crossings z≤83) :
    88≤peak := by
  have seeds : ∀ {x : Diagram}, Seed table x → Out table tops x := by
    intro x seed
    have born := seed_born seed
    cases seed with
    | curl _ _ top out => exact ⟨top,out,.inl born⟩
    | core _ _ top out => exact ⟨top,out,.inl born⟩
  have keep : ∀ {x y : Diagram}, Out table tops x → relation.third x y → Out table tops y := by
    intro x y inside side
    obtain ⟨top,out,kind⟩ := inside
    refine ⟨(KT84.Excursion.side_rank side).symm.trans top,
      fun fam => out (KT84.GapSide.third fam (back side)),?_⟩
    rcases kind with born|listed
    · exact seedSide (born_seed top out born) side
    · exact topSide listed side
  have downs : ∀ {x y : Diagram}, Out table tops x → relation.lower x y → K table y := by
    intro x y inside lo
    obtain ⟨top,out,kind⟩ := inside
    rcases kind with born|listed
    · exact seedDown (born_seed top out born) lo
    · exact topDown listed lo
  have leave : ∀ {x y : Diagram}, AtTop (K table) x → relation.lower x y → K table y := by
    intro x y top lo
    rcases KT84.Residual.split top with fam|rest
    · have n := KT84.Excursion.height top
      have strict := relation.rises _ _ (relation.undo _ _ lo)
      exact .inl ⟨lo.2.1,KT84.GapDown.lower fam lo,by omega⟩
    · exact KT84.Births.exits (T:=Out table tops) seeds keep downs rest lo
  have start : K table d84 := .inl ⟨rootCell.property,KT84.GapBirth.root_family,by change 84≤86; decide⟩
  apply Nat.le_of_not_gt
  intro h
  rcases KT84.Excursion.capped (K:=K table) KT84.Residual.ranks (low root down rows) leave start path (by omega) with inside|top
  · have n := (KT84.Residual.ranks inside).1
    omega
  · have n := KT84.Excursion.height top
    omega

#print axioms nest
#print axioms rii
#print axioms wide
#print axioms low
#print axioms first_drop
end KT84.Wide
