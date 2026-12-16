import Down08c
namespace KT84.Bottom09
open H7.Raw H7.Raw.Local KT84.StartDown KT84.Guarded KT84.Surface KT84.Piece04
open KT84.Kernel (seamHigh landing)
open KT84.Slice06 KT84.Side07 KT84.Down08
set_option maxHeartbeats 32000000
set_option maxRecDepth 40000

def candidates (word : Word) : List Arc :=
  (ring word).filter fun e => decide (e.1.over = e.2.over)

def possible (w : Word) (e : Arc) : Bool :=
  decide (kink e) || (decide (e.1.over = e.2.over) &&
    (candidates w).any (fun j => decide (lens e j)))

def scanNames (w : Word) (pairs : List (Nat × Nat)) :=
  (ring w).all fun e => !possible w e || decide ((e.1.name,e.2.name) ∈ pairs)

theorem adequate_of_names {rows : List Cell} {w : Word} {pairs : List (Nat × Nat)}
    (ok : scanNames w pairs = true)
    (ends : ∀ p ∈ pairs, Good rows (erase p.1 p.2 w)) : Adequate rows w := by
  intro e he bad
  have yes : possible w e = true := by
    rcases bad with k|⟨j,hj,z⟩
    · simp [possible,k]
    · have j' : j ∈ candidates w := List.mem_filter.mpr ⟨hj,decide_eq_true z.2.1⟩
      have any : ((candidates w).any fun j => decide (lens e j)) = true :=
        List.any_eq_true.mpr ⟨j,j',decide_eq_true z⟩
      simp [possible,z.1,any]
  have hit := List.all_eq_true.mp ok e he
  have mem : (e.1.name,e.2.name) ∈ pairs := by simpa [yes] using hit
  exact (KT84.Down08.equiv rows (renumber w _ _)).mpr (ends _ mem)

theorem good {z : Diagram} (h : kept localRows z) (l : (decode z).length = 2*crossings z) :
    Good localRows (decode z) := ⟨z,h,.refl _,l⟩

theorem high : Adequate localRows (decode seamHigh) := by
  refine adequate_of_names (pairs := [(85,85),(86,87),(87,86)]) (by decide +kernel) ?_
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl
  · rw [show erase (85,85).1 (85,85).2 (decode seamHigh) = decode row354 by decide +kernel]
    exact good k354 rfl
  · rw [show erase (86,87).1 (86,87).2 (decode seamHigh) = decode row1 by decide +kernel]
    exact good k1 rfl
  · rw [show erase (87,86).1 (87,86).2 (decode seamHigh) = decode row1 by decide +kernel]
    exact good k1 rfl

theorem landed : Adequate localRows (decode landing) := by
  refine adequate_of_names (pairs := [(85,85)]) (by decide +kernel) ?_
  intro p hp
  rw [List.mem_singleton.mp hp]
  rw [show erase (85,85).1 (85,85).2 (decode landing) = decode row1798 by decide +kernel]
  exact good k1798 rfl

theorem all_lower {d y : Diagram} (hd : Same seamHigh d ∨ Same landing d)
    (edge : relation.lower d y) : kept localRows y := by
  apply down _ edge
  rcases hd with hs|hl
  · exact (orbit hs.1).mp high
  · exact (orbit hl.1).mp landed

#print axioms adequate_of_names
#print axioms high
#print axioms landed
#print axioms all_lower
end KT84.Bottom09
