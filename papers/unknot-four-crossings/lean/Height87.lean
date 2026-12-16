import DoubleDown
import FacePairs

namespace KT84.Height87
open H7.Raw H7.Raw.Local KT84.Guarded KT84.Surface
open KT84.RootCurl (Curl85)
open KT84.DoubleSide (Double)
open KT84.Equivalence (same_sym same_trans)
open KT84.Kernel (triangle output same_refl)
set_option maxRecDepth 20000

/-- The remaining 86 rows may omit the entire double-curl family. -/
def domain (d : Diagram) :=
  validSigns d && d.visits.all (fun z => decide (0<z.natAbs ∧ z.natAbs≤crossings d))
structure Row where
  val : Diagram
  rank : crossings val=86
  registered : domain val=true

/-- Reconstruct a full checked face table from the actual path
    endpoint when this proposed representative is used. -/
theorem row_valid {r : Row} {x : Diagram} (same : Same r.val x) (actual : Valid x) : Valid r.val := by
  have ok := r.registered
  simp only [domain,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  exact KT84.Representative.valid actual (same_sym same) ok.1 ok.2
def Upper (table : List Row) (x : Diagram) :=
  Double x ∨ ∃ r∈table, Same r.val x
def Inside86 (table : List Row) (x : Diagram) :=
  (Same d84 x ∨ Curl85 x) ∨ Upper table x

theorem doubleRank {x : Diagram} (d : Double x) : crossings x=86 := by
  obtain ⟨parent,curl,k,p,h,eq⟩ := d
  have n := KT84.RootCurl.curl_rank curl
  have cost : crossings (KT84.Peel.mark (KT84.CutMark.cut parent.val k) p h)=crossings parent.val+1 := by
    simp [crossings,KT84.Peel.mark,KT84.CutMark.cut]
  have same := eq.2
  omega

theorem carry {table : List Row} {x y : Diagram} (a : Upper table x) (edge : Same x y) : Upper table y := by
  rcases a with ⟨parent,one,k,p,h,idn⟩|⟨row,mem,idn⟩
  · exact .inl ⟨parent,one,k,p,h,same_trans (same_sym edge) idn⟩
  · exact .inr ⟨row,mem,same_trans idn edge⟩

theorem twice {x y : Diagram} (old : Curl85 x) (birth : relation.birth x y) (cap : crossings y≤86) : Double y := by
  have n := KT84.RootCurl.curl_rank old
  cases birth.2.2 with
  | @one w i s h base site high =>
    obtain ⟨k,_,eq⟩ := KT84.CutMark.normalize (row:=⟨x,birth.1⟩) (parent:=⟨x,birth.1⟩)
      (high:=⟨y,birth.2.1⟩) (same_refl _) s h base high
    exact ⟨⟨x,birth.1⟩,old,k,s,h,eq⟩
  | @two w i g p h r base site high =>
    have size := high.2
    rw [addII_length] at size
    have lo := base.1.2
    omega

structure Entry (table : List Row) where
  diagram : Diagram
  upper : Upper table diagram

def rootCheck (table : List Row) (lookup : Nat → Nat → Bool → Bool → Bool → Option (Entry table)) :=
  KT84.FacePairs.check faces84 168 (fun i j p h r =>
    match lookup i j p h r with
    | none => false
    | some e => decide (e.diagram=KT84.FixedInsert.two d84 i j p h r))

theorem root_birth {table : List Row} {x y : Diagram}
    {lookup : Nat → Nat → Bool → Bool → Bool → Option (Entry table)} (checked : rootCheck table lookup=true)
    (root : Same d84 x) (birth : relation.birth x y) (cap : crossings y≤86) : Inside86 table y := by
  by_cases low : crossings y≤85
  · exact .inl (.inr (KT84.RootCurl.rise root birth low))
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
    have found :=  KT84.FacePairs.root (high:=yy) checked le lt view
    change (match lookup I J P H R with
      | none => false
      | some e => decide (e.diagram=KT84.FixedInsert.two d84 I J P H R))=true at found
    cases hit : lookup I J P H R with
    | none => simp [hit] at found
    | some e =>
      have eq : e.diagram=KT84.FixedInsert.two d84 I J P H R := by simpa [hit] using found
      have which := KT84.RawCandidates.same (row:=rootCell) (high:=yy) le P H R view
      have eGood := e.upper
      rw [eq] at eGood
      exact .inr (carry eGood (same_sym which))

def sideCheck (table : List Row) (row : Row) (entries : List (Entry table)) :=
  KT84.Side07.scan row.val (entries.map Entry.diagram)

theorem top_step {table : List Row} {x y : Diagram} (old : Upper table x) (move : relation.move x y)
    (limit : crossings y≤86)
    (down : ∀ r∈table, KT84.MarkedDown.Adequate KT84.CurlRows.rows (decode r.val))
    {cert : Row → List (Entry table)} (sides : table.all (fun r => sideCheck table r (cert r))=true) :
    Inside86 table y := by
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
    · have checked := List.all_eq_true.mp sides row mem
      obtain ⟨z,zmem,same⟩ := KT84.TwoExamined.scan_all (row_valid eq third.1) (same_sym eq) checked third
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp zmem
      exact .inr (carry e.upper same)

/-- A certificate for cap 86 needs no clauses for the 85→86 RI
    table and never supplies a guessed list of all geometric moves. -/
theorem first_drop {table : List Row} {lookup : Nat → Nat → Bool → Bool → Bool → Option (Entry table)}
    (root : rootCheck table lookup=true)
    (down : ∀ r∈table, KT84.MarkedDown.Adequate KT84.CurlRows.rows (decode r.val))
    {cert : Row → List (Entry table)} (sides : table.all (fun r => sideCheck table r (cert r))=true)
    {z : Diagram} {peak : Nat} (path : PeakPath relation.move crossings d84 z peak) (below : crossings z≤83) :
    87≤peak := by
  by_cases cap : peak≤86
  · have inSet := bounded_path_stays_inside (inside:=Inside86 table) (cap:=86)
      (fun {x y} hx move limit => by
        rcases hx with (base|curl)|top
        · rcases relation.casesOf _ _ move with birth|lo|third
          · exact root_birth root base birth limit
          · exact (KT84.RootSites.root_down base lo).elim
          · exact (KT84.RootSites.root_third base third).elim
        · rcases relation.casesOf _ _ move with birth|lo|third
          · exact .inr (.inl (twice curl birth limit))
          · exact .inl (.inl (KT84.RootCurl.curl_down curl lo))
          · exact (KT84.RootCurl.curl_third curl third).elim
        · exact top_step top move limit down sides) path cap (.inl (.inl (same_refl _)))
    rcases inSet with (base|curl)|twice|⟨row,_,eq⟩
    · have n : crossings z=84 := base.2.symm.trans rfl
      omega
    · have n := KT84.RootCurl.curl_rank curl
      omega
    · have n := doubleRank twice
      omega
    · have n := eq.2.symm.trans row.rank
      omega
  · omega

#print axioms twice
#print axioms root_birth
#print axioms top_step
#print axioms first_drop
end KT84.Height87
