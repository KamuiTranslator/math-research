import Cap86Join
import RowScan

/- The cap-86 row check with E13's word scan in place of Side07.scan.
   Sites are three traversal edges whose first edge has two over visits.
   Cap86Batch and its accepted rows are unchanged. -/
namespace KT84.Cap86Fast
open H7.Raw H7.Raw.Local KT84.Guarded KT84.Surface KT84.Height87 KT84.Cap86Join
open KT84.Equivalence (same_sym same_trans)
open KT84.Kernel (flip3)
set_option maxRecDepth 40000
set_option maxHeartbeats 40000000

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

theorem all_third {row : Row} {sites : List Site} (ok : sideCheck row.val sites=true)
    {x y : Diagram} (eq : Same row.val x) (move : relation.third x y) :
    ∃ s∈sites, Same s.dest y := by
  unfold sideCheck at ok
  rw [Bool.and_eq_true] at ok
  obtain ⟨e,mem,land⟩ := KT84.RowScan.third (row_valid eq move.1) (same_sym eq) ok.1 move
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp mem
  have one := List.all_eq_true.mp ok.2 s hs
  unfold Site.accepted at one
  rw [Bool.and_eq_true] at one
  exact ⟨s,hs,same_trans (KT84.WordReceipt.same (of_decide_eq_true one.1) one.2) land⟩

/-- A row closes once each listed destination is tracked. -/
theorem side_closed {table : List Row} {row : Row} {sites : List Site}
    (ok : sideCheck row.val sites=true) (known : ∀ s∈sites, Upper table s.dest) : SideClosed table row := by
  intro x y eq move
  obtain ⟨s,listed,same⟩ := all_third ok eq move
  exact KT84.Height87.carry (known s listed) same

#print axioms all_third
#print axioms side_closed
end KT84.Cap86Fast
