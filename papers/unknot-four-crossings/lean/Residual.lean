import GapBirth
import Cap86Join

namespace KT84.Residual
open H7.Raw H7.Raw.Local KT84.Guarded KT84.Surface KT84.Height87
open KT84.GapErase (Family)
open KT84.Excursion (AtTop)
open KT84.Cap86Join (RootClosed SideClosed upper_step)

def Core (table : List Row) (x : Diagram) : Prop := ∃ r∈table, Same r.val x

/-- The lower set: every valid gap family member up to 86 crossings and
    the remaining 86 crossing rows. -/
def K (table : List Row) (x : Diagram) : Prop :=
  (Valid x ∧ Family x ∧ crossings x≤86) ∨ (Valid x ∧ Core table x)

theorem ranks {table : List Row} {x : Diagram} (inside : K table x) : 84≤crossings x ∧ crossings x≤86 := by
  rcases inside with ⟨vx,fam,cap⟩|⟨_,r,_,eq⟩
  · exact ⟨KT84.GapFloor.ranks vx fam,cap⟩
  · have n := eq.2.symm.trans r.rank
    omega

theorem of_inside {table : List Row} {x : Diagram} (vx : Valid x) (inside : Inside86 table x) : K table x := by
  have cap := (KT84.Excursion.levels inside).2
  rcases inside with (base|curl)|two|core
  · exact .inl ⟨vx,KT84.GapBirth.of_root base,cap⟩
  · exact .inl ⟨vx,KT84.GapBirth.of_curl curl,cap⟩
  · exact .inl ⟨vx,KT84.GapBirth.of_double two,cap⟩
  · exact .inr ⟨vx,core⟩

theorem low {table : List Row}
    (root : RootClosed table)
    (down : ∀ r∈table, KT84.MarkedDown.Adequate KT84.CurlRows.rows (decode r.val))
    (sides : ∀ r∈table, SideClosed table r)
    {x y : Diagram} (hx : K table x) (step : relation.move x y) (cap : crossings y≤86) : K table y := by
  rcases hx with ⟨vx,fam,_⟩|⟨_,core⟩
  · have floor := KT84.GapFloor.ranks vx fam
    rcases relation.casesOf _ _ step with birth|lo|side
    · by_cases base : crossings x=84
      · exact of_inside birth.2.1 (root x y (KT84.GapFloor.root vx fam base) birth cap)
      · exact .inl ⟨birth.2.1,KT84.GapBirth.rise_one fam birth (by omega),cap⟩
    · exact .inl ⟨lo.2.1,KT84.GapDown.lower fam lo,cap⟩
    · exact .inl ⟨side.2.1,KT84.GapSide.third fam side,cap⟩
  · have vy : Valid y := by
      rcases relation.casesOf _ _ step with birth|lo|side
      · exact birth.2.1
      · exact lo.2.1
      · exact side.2.1
    exact of_inside vy (upper_step (.inr core) step cap down sides)

/-- The states at 87 that leave the gap family. Two births enter it and
    type III moves continue it. No finite table is assumed for it. -/
inductive Rest (table : List Row) : Diagram → Prop where
  | two {x y} : Valid x → Family x → crossings x=85 → relation.birth x y → crossings y=87 →
      ¬Family y → Rest table y
  | core {x y} : Core table x → relation.birth x y → crossings y=87 → ¬Family y → Rest table y
  | third {x y} : Rest table x → relation.third x y → Rest table y

theorem back {x y : Diagram} (side : relation.third x y) : relation.third y x :=
  ⟨side.2.1,side.1,side.2.2.symm⟩

/-- No type III chain returns from the residue to the family. -/
theorem outside {table : List Row} {x : Diagram} (rest : Rest table x) : ¬Family x := by
  induction rest with
  | two _ _ _ _ _ out => exact out
  | core _ _ _ out => exact out
  | third _ side ih => exact fun fam => ih (KT84.GapSide.third fam (back side))

theorem split {table : List Row} {x : Diagram} (top : AtTop (K table) x) : Family x ∨ Rest table x := by
  classical
  induction top with
  | @birth x y inside up rank =>
    by_cases out : Family y
    · exact .inl out
    rcases inside with ⟨vx,fam,_⟩|⟨_,core⟩
    · have floor := KT84.GapFloor.ranks vx fam
      have size := up_size up.2.2
      by_cases near : crossings y≤crossings x+1
      · exact .inl (KT84.GapBirth.rise_one fam up near)
      · exact .inr (.two vx fam (by omega) up rank out)
    · exact .inr (.core core up rank out)
  | @third x y _ side ih =>
    rcases ih with fam|rest
    · exact .inl (KT84.GapSide.third fam side)
    · exact .inr (.third rest side)

/-- The bound 88 from the three facts about the 86 crossing rows and one
    remaining obligation on descents that start outside the gap family.
    This statement does not prove any of its four premises. -/
theorem first_drop {table : List Row}
    (root : RootClosed table)
    (down : ∀ r∈table, KT84.MarkedDown.Adequate KT84.CurlRows.rows (decode r.val))
    (sides : ∀ r∈table, SideClosed table r)
    (exits : ∀ {x y : Diagram}, Rest table x → relation.lower x y → K table y)
    {z : Diagram} {peak : Nat} (path : PeakPath relation.move crossings d84 z peak) (below : crossings z≤83) :
    88≤peak := by
  apply Nat.le_of_not_gt
  intro h
  have start : K table d84 := .inl ⟨rootCell.property,KT84.GapBirth.root_family,by change 84≤86; decide⟩
  have leave : ∀ {x y : Diagram}, AtTop (K table) x → relation.lower x y → K table y := by
    intro x y top lo
    rcases split top with fam|rest
    · have n := KT84.Excursion.height top
      have strict := relation.rises _ _ (relation.undo _ _ lo)
      exact .inl ⟨lo.2.1,KT84.GapDown.lower fam lo,by omega⟩
    · exact exits rest lo
  rcases KT84.Excursion.capped (K:=K table) ranks (low root down sides) leave start path (by omega) with inside|top
  · have n := (ranks inside).1
    omega
  · have n := KT84.Excursion.height top
    omega

#print axioms low
#print axioms outside
#print axioms split
#print axioms first_drop
end KT84.Residual
