import GapErase

namespace KT84.GapFloor
open H7.Raw H7.Raw.Local KT84.Guarded KT84.GapChart KT84.GapErase

theorem root_width : (decode d84).length=168 := by decide +kernel

theorem tail_bound (c : Chart) (o a : Visit) (w : Word) : w.length≤(tailWord c.fill o a w).length := by
  induction w generalizing a with
  | nil => exact Nat.zero_le _
  | cons b w ih =>
    have step := ih b
    simp only [tailWord,List.length_cons,List.length_append]
    omega

theorem tail_equal (c : Chart) (o a : Visit) (w : Word) (tight : (tailWord c.fill o a w).length=w.length) :
    tailWord c.fill o a w=w := by
  induction w generalizing a with
  | nil => exact List.length_eq_zero_iff.mp (show (tailWord c.fill o a []).length=0 from tight)
  | cons b w ih =>
    have lower := tail_bound c o b w
    have len := tight
    simp only [tailWord,List.length_cons,List.length_append] at len
    have empty : c.fill (a,b)=[] := List.length_eq_zero_iff.mp (by omega)
    have rest : (tailWord c.fill o b w).length=w.length := by omega
    simp [tailWord,empty,ih b rest]

theorem inflate_bound (c : Chart) (w : Word) : w.length≤(inflate c.fill w).length := by
  cases w with
  | nil => exact Nat.zero_le _
  | cons a t =>
    have lower := tail_bound c a a t
    simp only [inflate,List.length_cons]
    omega

theorem inflate_equal (c : Chart) (w : Word) (tight : (inflate c.fill w).length=w.length) :
    inflate c.fill w=w := by
  cases w with
  | nil => rfl
  | cons a t =>
    simp only [inflate,List.length_cons] at tight
    have rest : (tailWord c.fill a a t).length=t.length := by omega
    simp [inflate,tail_equal c a a t rest]

theorem width (c : Chart) : (decode d84).length≤c.word.length := inflate_bound c _

theorem no_extra (c : Chart) (tight : c.word.length=(decode d84).length) : c.word=decode d84 :=
  inflate_equal c _ tight

/-- A guarded member has at least the 168 root visits, so the empty
    diagram allowed by Valid is excluded before span is applied. -/
theorem positive {d : Diagram} (valid : KT84.Surface.Valid d) (wide : 168≤d.visits.length) :
    0<crossings d := by
  apply Nat.lt_of_not_ge
  intro h
  have labels := KT84.Inventory.labels valid
  have room : 0<d.visits.length := by omega
  have mem : d.visits[0]'room∈d.visits := List.mem_of_getElem? (List.getElem?_eq_getElem room)
  have bound := labels _ mem
  omega

theorem size {d : Diagram} (valid : KT84.Surface.Valid d) (members : Family d) :
    168≤d.visits.length ∧ d.visits.length=2*crossings d := by
  obtain ⟨c,eq⟩ := members
  have len := orbit_length eq
  have base := width c
  have root := root_width
  have raw : (decode d).length=d.visits.length := by simp only [decode,List.length_map]
  have wide : 168≤d.visits.length := by omega
  exact ⟨wide,KT84.StoredFold.span valid (positive valid wide)⟩

theorem ranks {d : Diagram} (valid : KT84.Surface.Valid d) (members : Family d) : 84≤crossings d := by
  obtain ⟨wide,span⟩ := size valid members
  omega

theorem root {d : Diagram} (valid : KT84.Surface.Valid d) (members : Family d)
    (rank : crossings d=84) : Same d84 d := by
  obtain ⟨_,span⟩ := size valid members
  obtain ⟨c,eq⟩ := members
  have raw : (decode d).length=d.visits.length := by simp only [decode,List.length_map]
  have tight : c.word.length=(decode d84).length := by
    have len := orbit_length eq
    have base := root_width
    omega
  have orig := no_extra c tight
  have same : Orbit (decode d) (decode d84) := by rw [← orig]; exact eq
  have low : crossings d84=84 := rfl
  exact ⟨.sym same,low.trans rank.symm⟩

#print axioms width
#print axioms no_extra
#print axioms ranks
#print axioms root
end KT84.GapFloor
