import WordReceipt

namespace KT84.Cap86Batch
open H7.Raw H7.Raw.Local KT84.Guarded KT84.Surface KT84.Height87
open KT84.Kernel (output triangle)
open KT84.Equivalence (same_sym same_trans)
set_option maxRecDepth 40000
set_option maxHeartbeats 32000000

private theorem andTrue {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  simpa only [Bool.and_eq_true] using h

structure Erasure where
  first : Nat
  second : Nat
  cut : Nat

def Erasure.pair (erase : Erasure) : Nat × Nat := (erase.first, erase.second)

def erasureWord (d : Diagram) (entry : Erasure) :=
  H7.Raw.Local.erase entry.first entry.second (decode d)

def downCheck (d : Diagram) (erasures : List Erasure) :=
  KT84.Bottom09.scanNames (decode d) (erasures.map Erasure.pair) &&
  erasures.all (fun entry => KT84.WordReceipt.check d84 (erasureWord d entry) entry.cut)

theorem down {d : Diagram} {erasures : List Erasure} (ok : downCheck d erasures = true) :
    KT84.MarkedDown.Adequate KT84.CurlRows.rows (decode d) := by
  have checks := andTrue ok
  apply KT84.WordReceipt.adequate checks.1
  intro pair member
  obtain ⟨entry, listed, rfl⟩ := List.mem_map.mp member
  exact KT84.WordReceipt.root (List.all_eq_true.mp checks.2 entry listed)

structure Triangle where
  first : Nat
  second : Nat
  third : Nat
  cut : Nat
  dest : Diagram

def Triangle.image (d : Diagram) (site : Triangle) :=
  output d site.first site.second site.third

def Triangle.accepted (d : Diagram) (site : Triangle) :=
  triangle d site.first site.second site.third &&
  decide (crossings site.dest = crossings (site.image d)) &&
  KT84.WordReceipt.check site.dest (decode (site.image d)) site.cut

def sideCheck (row : Row) (sites : List Triangle) :=
  KT84.Side07.scan row.val (sites.map (Triangle.image row.val)) &&
  sites.all (Triangle.accepted row.val)

theorem allThird {row : Row} {sites : List Triangle} (ok : sideCheck row sites = true)
    {x y : Diagram} (eq : Same row.val x) (move : relation.third x y) :
    ∃ entry ∈ sites, Same entry.dest y := by
  have checks := andTrue ok
  obtain ⟨raw, mem, step⟩ := KT84.TwoExamined.scan_all (row_valid eq move.1)
    (same_sym eq) checks.1 move
  obtain ⟨site, listed, rfl⟩ := List.mem_map.mp mem
  have terms := andTrue (List.all_eq_true.mp checks.2 site listed)
  have same := KT84.WordReceipt.same (of_decide_eq_true (andTrue terms.1).2) terms.2
  exact ⟨site, listed, same_trans same step⟩

#print axioms down
#print axioms allThird
end KT84.Cap86Batch
