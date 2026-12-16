import Bottom09
namespace KT84.Bind13
open H7.Raw H7.Raw.Local KT84.Surface KT84.Guarded KT84.Piece04 KT84.Slice06 KT84.Side07
open KT84.Kernel (seamHigh landing triangle output same_refl)
open KT84.Equivalence (same_trans same_sym)
set_option maxRecDepth 30000

def bound (rows : List Cell) := records.all (fun p =>
  decide (((rootCell :: rows)[p.1]?).map Subtype.val = some p.2.val))

theorem inject_rows {rows : List Cell} (h : bound rows = true) {x : Diagram}
    (small : kept localRows x) : kept rows x := by
  obtain ⟨v,a,ha,hc,hx⟩ := small
  refine ⟨v,a,?_,hc,hx⟩
  rcases List.mem_cons.mp ha with rfl|tail
  · simp
  obtain ⟨p,hp,eq⟩ := List.mem_map.mp tail
  have he : ((rootCell :: rows)[p.1]?).map Subtype.val = some p.2.val :=
    of_decide_eq_true (List.all_eq_true.mp h p hp)
  cases found : (rootCell :: rows)[p.1]? with
  | none => simp [found] at he
  | some b =>
    rw [found] at he
    have same : b = p.2 := Subtype.ext (Option.some.inj he)
    exact same.trans eq ▸ List.mem_of_getElem? found

def Transport (d : Diagram) :=
  ∀ y, relation.third d y → ∃ p q r, triangle d p q r = true ∧ Same (output d p q r) y

theorem inject_side {rows : List Cell} (h : bound rows = true)
    {d : Diagram} (which : d = seamHigh ∨ d = landing)
    {p q r : Nat} (ok : triangle d p q r = true) : topOK rows (output d p q r) := by
  have best : topOK localRows (output d p q r) := by
    rcases which with rfl | rfl
    · exact from_seam p q r ok
    · exact from_landing p q r ok
  obtain ⟨v,n,z,e,hz⟩ := best
  exact ⟨v,n,z,e,inject_rows h hz⟩

theorem examined_at {rows : List Cell} (h : bound rows = true)
    {d : Diagram} (which : d = seamHigh ∨ d = landing)
    (transport : Transport d) : Examined relation (kept rows) d := by
  constructor
  · intro y e
    have same : Same seamHigh d ∨ Same landing d := by
      rcases which with rfl|rfl
      · exact .inl (same_refl _)
      · exact .inr (same_refl _)
    exact inject_rows h (KT84.Bottom09.all_lower same e)
  · intro y step
    obtain ⟨p,q,r,tri,eq⟩ := transport y step
    obtain ⟨_,n,z,e,k⟩ := inject_side h which tri
    exact .inr ⟨eq.2.symm.trans n,z,⟨step.2.1,e.2.1,down_orbit eq (same_refl _) e.2.2⟩,k⟩

#print axioms inject_rows
#print axioms inject_side
#print axioms examined_at
end KT84.Bind13
