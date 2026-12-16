import Births

namespace KT84.OneStep
open H7.Raw H7.Raw.Local KT84.Guarded KT84.Surface KT84.Height87
open KT84.GapErase (Family)
open KT84.Cap86Join (RootClosed SideClosed)
open KT84.Excursion (AtTop)
open KT84.Residual (Core K Rest back low)
open KT84.Births (Seed)

/-- One birth out of the lower set. -/
def Born (table : List Row) (x : Diagram) : Prop := ∃ a, K table a ∧ relation.birth a x

/-- A listed 87 crossing diagram, up to the decorated orbit. -/
def Top (tops : List Diagram) (x : Diagram) : Prop := ∃ r∈tops, Same r x

theorem seed_born {table : List Row} {x : Diagram} (seed : Seed table x) : Born table x := by
  cases seed with
  | curl one up _ _ =>
    have n := KT84.RootCurl.curl_rank one
    exact ⟨_,.inl ⟨up.1,KT84.GapBirth.of_curl one,by omega⟩,up⟩
  | core old up _ _ => exact ⟨_,.inr ⟨up.1,old⟩,up⟩

/-- A birth into 87 outside the gap family has one of the two seed parents.
    This is the complete list of exits from the family at that height. -/
theorem born_seed {table : List Row} {x : Diagram} (top : crossings x=87) (out : ¬Family x)
    (born : Born table x) : Seed table x := by
  obtain ⟨a,inside,up⟩ := born
  rcases inside with ⟨va,fam,cap⟩|⟨_,core⟩
  · by_cases near : crossings x≤crossings a+1
    · exact (out (KT84.GapBirth.rise_one fam up near)).elim
    · have size := up_size up.2.2
      exact .curl (KT84.GapFirst.curl va fam (by omega)) up top out
  · exact .core core up top out

/-- The invariant at 87 outside the gap family. -/
def Out (table : List Row) (tops : List Diagram) (x : Diagram) : Prop :=
  crossings x=87 ∧ ¬Family x ∧ (Born table x ∨ Top tops x)

/-- The open premise of Residual.first_drop needs a single type III step
    from each seed and each listed top diagram. A step may land on another
    birth or on the list, so no chain of type III moves is enumerated. -/
theorem first_drop {table : List Row} {tops : List Diagram} (root : RootClosed table)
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
  have sides : ∀ {x y : Diagram}, Out table tops x → relation.third x y → Out table tops y := by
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
  exact KT84.Births.first_drop (T:=Out table tops) root down rows seeds sides downs path below

/-- Low closure and exits give the audit interface for the lower set
    together with its excursions at 87. -/
theorem audit {L : Diagram → Prop} (start : L d84) (ranks : ∀ {x}, L x → 84≤crossings x ∧ crossings x≤86)
    (closed : ∀ {x y}, L x → relation.move x y → crossings y≤86 → L y)
    (exits : ∀ {x y}, AtTop L x → relation.lower x y → L y) :
    Audit relation (fun x => L x ∨ AtTop L x) := by
  have stored : ∀ x, (L x ∨ AtTop L x) → Examined relation (fun x => L x ∨ AtTop L x) x := by
    intro x inside
    refine ⟨?_,?_⟩
    · intro y lo
      have strict := relation.rises _ _ (relation.undo _ _ lo)
      rcases inside with base|top
      · have n := (ranks base).2
        exact .inl (closed base (Or.inr (Or.inl lo)) (by omega))
      · exact .inl (exits top lo)
    · intro y side
      have level := KT84.Excursion.side_rank side
      rcases inside with base|top
      · have n := (ranks base).2
        exact .inl (.inl (closed base (Or.inr (Or.inr side)) (by omega)))
      · exact .inl (.inr (.third top side))
  refine ⟨.inl start,?_,?_,stored,?_⟩
  · intro x inside
    rcases inside with base|top
    · exact (ranks base).1
    · have n := KT84.Excursion.height top
      omega
  · intro x y inside up small
    rcases inside with base|top
    · exact .inl (closed base (Or.inl up) (by omega))
    · have n := KT84.Excursion.height top
      have strict := relation.rises _ _ up
      omega
  · intro x y inside up rank
    rcases inside with base|top
    · exact stored y (.inr (.birth base up rank))
    · have n := KT84.Excursion.height top
      have strict := relation.rises _ _ up
      omega

#print axioms seed_born
#print axioms born_seed
#print axioms first_drop
#print axioms audit
end KT84.OneStep
