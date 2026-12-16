import Height87

namespace KT84.Excursion
open H7.Raw H7.Raw.Local KT84.Guarded KT84.Surface KT84.Height87

theorem levels {table : List Row} {x : Diagram} (inside : Inside86 table x) :
    84≤crossings x ∧ crossings x≤86 := by
  rcases inside with (base|curl)|two|⟨row,_,eq⟩
  · have n : crossings x=84 := base.2.symm.trans rfl
    omega
  · have n := KT84.RootCurl.curl_rank curl
    omega
  · have n := doubleRank two
    omega
  · have n := eq.2.symm.trans row.rank
    omega

theorem low_step {table : List Row}
    {lookup : Nat → Nat → Bool → Bool → Bool → Option (Entry table)} (root : rootCheck table lookup=true)
    (down : ∀ r∈table, KT84.MarkedDown.Adequate KT84.CurlRows.rows (decode r.val))
    {cert : Row → List (Entry table)} (sides : table.all (fun r => sideCheck table r (cert r))=true)
    {x y : Diagram} (hx : Inside86 table x) (step : relation.move x y) (cap : crossings y≤86) :
    Inside86 table y := by
  rcases hx with (base|curl)|upper
  · rcases relation.casesOf _ _ step with birth|lo|third
    · exact root_birth root base birth cap
    · exact (KT84.RootSites.root_down base lo).elim
    · exact (KT84.RootSites.root_third base third).elim
  · rcases relation.casesOf _ _ step with birth|lo|third
    · exact .inr (.inl (twice curl birth cap))
    · exact .inl (.inl (KT84.RootCurl.curl_down curl lo))
    · exact (KT84.RootCurl.curl_third curl third).elim
  · exact top_step upper step cap down sides

theorem side_rank {x y : Diagram} (s : relation.third x y) : crossings x=crossings y := by
  obtain ⟨p,q,r,_,eq⟩ := KT84.TriangleCarry.all_third _ _ s
  exact eq.2

/-- One actual ascent followed by any finite number of horizontal moves. -/
inductive AtTop (K : Diagram → Prop) : Diagram → Prop where
  | birth {x y} : K x → relation.birth x y → crossings y=87 → AtTop K y
  | third {x y} : AtTop K x → relation.third x y → AtTop K y

theorem height {K x} (h : AtTop K x) : crossings x=87 := by
  induction h with
  | birth _ _ rank => exact rank
  | third _ side ih => exact (side_rank side).symm.trans ih

theorem capped {K : Diagram → Prop} (ranks : ∀ {x}, K x → 84≤crossings x ∧ crossings x≤86)
    (low : ∀ {x y}, K x → relation.move x y → crossings y≤86 → K y)
    (exits : ∀ {x y}, AtTop K x → relation.lower x y → K y)
    {s z peak} (start : K s) (path : PeakPath relation.move crossings s z peak) (cap : peak≤87) :
    K z ∨ AtTop K z := by
  apply bounded_path_stays_inside (inside:=fun x => K x ∨ AtTop K x) (cap:=87) _ path cap (.inl start)
  intro x y inside edge limit
  rcases inside with base|top
  · by_cases short : crossings y≤86
    · exact .inl (low base edge short)
    have n := (ranks base).2
    rcases relation.casesOf _ _ edge with birth|down|side
    · exact .inr (.birth base birth (by omega))
    · have lt := relation.rises _ _ (relation.undo _ _ down)
      omega
    · have eq := side_rank side
      omega
  · have n := height top
    rcases relation.casesOf _ _ edge with birth|down|side
    · have lt := relation.rises _ _ birth
      omega
    · exact .inl (exits top down)
    · exact .inr (.third top side)

theorem first_drop {table : List Row}
    {lookup : Nat → Nat → Bool → Bool → Bool → Option (Entry table)} (root : rootCheck table lookup=true)
    (down : ∀ r∈table, KT84.MarkedDown.Adequate KT84.CurlRows.rows (decode r.val))
    {cert : Row → List (Entry table)} (sides : table.all (fun r => sideCheck table r (cert r))=true)
    (exits : ∀ {x y}, AtTop (Inside86 table) x → relation.lower x y → Inside86 table y)
    {z peak} (path : PeakPath relation.move crossings d84 z peak) (below : crossings z≤83) : 88≤peak := by
  apply Nat.le_of_not_gt
  intro h
  have start : Inside86 table d84 := .inl (.inl (KT84.Kernel.same_refl _))
  rcases capped levels (low_step root down sides) exits start path (by omega) with inside|top
  · have n := (levels inside).1
    omega
  · have n := height top
    omega

#print axioms low_step
#print axioms side_rank
#print axioms capped
#print axioms first_drop
end KT84.Excursion
