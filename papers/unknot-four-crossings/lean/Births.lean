import Residual
import GapFirst

namespace KT84.Births
open H7.Raw H7.Raw.Local KT84.Guarded KT84.Surface KT84.Height87
open KT84.GapErase (Family)
open KT84.Cap86Join (RootClosed SideClosed)
open KT84.Residual (Core K Rest)
open KT84.RootCurl (Curl85)

/-- The two kinds of parent of a first state outside the gap family. -/
inductive Seed (table : List Row) : Diagram → Prop where
  | curl {x y} : Curl85 x → relation.birth x y → crossings y=87 → ¬Family y → Seed table y
  | core {x y} : Core table x → relation.birth x y → crossings y=87 → ¬Family y → Seed table y

/-- Any finite number of type III moves. -/
inductive Sides (s : Diagram) : Diagram → Prop where
  | stop : Sides s s
  | next {y z} : Sides s y → relation.third y z → Sides s z

theorem source {table : List Row} {x : Diagram} (rest : Rest table x) : ∃ s, Seed table s ∧ Sides s x := by
  induction rest with
  | two vx fam rank up top out => exact ⟨_,.curl (KT84.GapFirst.curl vx fam rank) up top out,.stop⟩
  | core old up top out => exact ⟨_,.core old up top out,.stop⟩
  | third _ side ih =>
    obtain ⟨s,seed,path⟩ := ih
    exact ⟨s,seed,.next path side⟩

/-- Any property T that holds at the seeds, is kept by type III moves and
    descends into K settles the remaining premise. T need not be a finite
    table. -/
theorem exits {table : List Row} {T : Diagram → Prop} (seeds : ∀ {x}, Seed table x → T x)
    (sides : ∀ {x y}, T x → relation.third x y → T y) (downs : ∀ {x y}, T x → relation.lower x y → K table y)
    {x y : Diagram} (rest : Rest table x) (lo : relation.lower x y) : K table y := by
  obtain ⟨s,seed,path⟩ := source rest
  have carried : T x := by
    clear lo rest
    induction path with
    | stop => exact seeds seed
    | next _ side ih => exact sides ih side
  exact downs carried lo

theorem first_drop {table : List Row} {T : Diagram → Prop} (root : RootClosed table)
    (down : ∀ r∈table, KT84.MarkedDown.Adequate KT84.CurlRows.rows (decode r.val))
    (rows : ∀ r∈table, SideClosed table r) (seeds : ∀ {x}, Seed table x → T x)
    (sides : ∀ {x y}, T x → relation.third x y → T y) (downs : ∀ {x y}, T x → relation.lower x y → K table y)
    {z : Diagram} {peak : Nat} (path : PeakPath relation.move crossings d84 z peak) (below : crossings z≤83) :
    88≤peak :=
  KT84.Residual.first_drop root down rows (fun rest lo => exits seeds sides downs rest lo) path below

#print axioms source
#print axioms exits
#print axioms first_drop
end KT84.Births
