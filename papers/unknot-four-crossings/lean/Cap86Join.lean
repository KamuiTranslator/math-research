import Cap86Batch
import Excursion

/- Assembly layer between the generated cap-86 rows and D11/E1.
   D11 asks for a Boolean sideCheck over a whole table whose entries already
   carry Upper proofs. The generated rows prove their third moves one file at a
   time. These versions take the propositions that the Boolean checks are used
   to obtain, so separately checked rows can be combined. D11 and E1 are
   unchanged; the step and path arguments below follow their proofs. -/
namespace KT84.Cap86Join
open H7.Raw H7.Raw.Local KT84.Guarded KT84.Surface KT84.Height87

/-- Every actual third move out of one row ends in the tracked 86 family. -/
def SideClosed (table : List Row) (r : Row) : Prop :=
  ∀ x y : Diagram, Same r.val x → relation.third x y → Upper table y

/-- Every actual birth from the root, capped at 86, stays in the tracked set. -/
def RootClosed (table : List Row) : Prop :=
  ∀ x y : Diagram, Same d84 x → relation.birth x y → crossings y≤86 → Inside86 table y

theorem root_of_check {table : List Row}
    {lookup : Nat → Nat → Bool → Bool → Bool → Option (Entry table)}
    (checked : rootCheck table lookup=true) : RootClosed table :=
  fun _ _ base birth cap => root_birth checked base birth cap

theorem all_nil {α : Type} {P : α → Prop} : ∀ e∈([] : List α), P e := by
  intro e he
  cases he

theorem all_cons {α : Type} {P : α → Prop} {a : α} {l : List α} (h : P a) (t : ∀ e∈l, P e) :
    ∀ e∈a::l, P e := by
  intro e he
  cases he with
  | head => exact h
  | tail _ m => exact t e m

theorem of_row {table : List Row} {d : Diagram} {r : Row} (mem : r∈table) (eq : r.val=d) :
    Upper table d := by
  subst eq
  exact .inr ⟨r,mem,KT84.Kernel.same_refl _⟩

/-- A generated row closes once each listed destination is tracked. -/
theorem side_closed {table : List Row} {row : Row} {sites : List KT84.Cap86Batch.Triangle}
    (ok : KT84.Cap86Batch.sideCheck row sites=true)
    (known : ∀ e∈sites, Upper table e.dest) : SideClosed table row := by
  intro x y eq move
  obtain ⟨entry,listed,same⟩ := KT84.Cap86Batch.allThird ok eq move
  exact KT84.Height87.carry (known entry listed) same

theorem upper_step {table : List Row} {x y : Diagram} (old : Upper table x) (move : relation.move x y)
    (limit : crossings y≤86)
    (down : ∀ r∈table, KT84.MarkedDown.Adequate KT84.CurlRows.rows (decode r.val))
    (sides : ∀ r∈table, SideClosed table r) : Inside86 table y := by
  have count : crossings x=86 := old.elim doubleRank (fun ⟨r,_,e⟩ => e.2.symm.trans r.rank)
  rcases relation.casesOf _ _ move with up|lo|third
  · have strict := relation.rises _ _ up
    omega
  · rcases old with m|⟨row,mem,eq⟩
    · exact .inl (KT84.DoubleDown.all m lo)
    · have smaller := relation.rises _ _ (relation.undo _ _ lo)
      exact .inl (KT84.CurlRows.classify (KT84.MarkedDown.down ((KT84.MarkedDown.orbit eq.1).mp (down row mem)) (by omega) lo))
  · rcases old with m|⟨row,mem,eq⟩
    · exact (KT84.DoubleSide.no_third m third).elim
    · exact .inr (sides row mem x y eq third)

theorem inside_step {table : List Row} (root : RootClosed table)
    (down : ∀ r∈table, KT84.MarkedDown.Adequate KT84.CurlRows.rows (decode r.val))
    (sides : ∀ r∈table, SideClosed table r)
    {x y : Diagram} (hx : Inside86 table x) (step : relation.move x y) (cap : crossings y≤86) :
    Inside86 table y := by
  rcases hx with (base|curl)|upper
  · rcases relation.casesOf _ _ step with birth|lo|third
    · exact root x y base birth cap
    · exact (KT84.RootSites.root_down base lo).elim
    · exact (KT84.RootSites.root_third base third).elim
  · rcases relation.casesOf _ _ step with birth|lo|third
    · exact .inr (.inl (twice curl birth cap))
    · exact .inl (.inl (KT84.RootCurl.curl_down curl lo))
    · exact (KT84.RootCurl.curl_third curl third).elim
  · exact upper_step upper step cap down sides

/-- Propositional form of Height87.first_drop. -/
theorem drop87 {table : List Row} (root : RootClosed table)
    (down : ∀ r∈table, KT84.MarkedDown.Adequate KT84.CurlRows.rows (decode r.val))
    (sides : ∀ r∈table, SideClosed table r)
    {z : Diagram} {peak : Nat} (path : PeakPath relation.move crossings d84 z peak) (below : crossings z≤83) :
    87≤peak := by
  by_cases cap : peak≤86
  · have inSet := bounded_path_stays_inside (inside:=Inside86 table) (cap:=86)
      (fun {x y} hx move limit => inside_step root down sides hx move limit)
      path cap (.inl (.inl (KT84.Kernel.same_refl _)))
    have n := (KT84.Excursion.levels inSet).1
    omega
  · omega

/-- Propositional form of Excursion.first_drop. The height-87 exits remain
    an explicit hypothesis; the cap-86 rows do not prove it. -/
theorem drop88 {table : List Row} (root : RootClosed table)
    (down : ∀ r∈table, KT84.MarkedDown.Adequate KT84.CurlRows.rows (decode r.val))
    (sides : ∀ r∈table, SideClosed table r)
    (exits : ∀ {x y : Diagram}, KT84.Excursion.AtTop (Inside86 table) x → relation.lower x y → Inside86 table y)
    {z : Diagram} {peak : Nat} (path : PeakPath relation.move crossings d84 z peak) (below : crossings z≤83) :
    88≤peak := by
  apply Nat.le_of_not_gt
  intro h
  have start : Inside86 table d84 := .inl (.inl (KT84.Kernel.same_refl _))
  rcases KT84.Excursion.capped KT84.Excursion.levels (inside_step root down sides) exits start path (by omega) with inside|top
  · have n := (KT84.Excursion.levels inside).1
    omega
  · have n := KT84.Excursion.height top
    omega

#print axioms root_of_check
#print axioms side_closed
#print axioms upper_step
#print axioms inside_step
#print axioms drop87
#print axioms drop88
end KT84.Cap86Join
