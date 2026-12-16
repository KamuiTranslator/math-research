import NormalSide

namespace KT84.RIShell
open H7.Raw H7.Raw.Local KT84.Guarded KT84.NormalSide
open KT84.LensAtMark (old)
open KT84.ShadowBigon (sides Shadow)
open KT84.Peel (mark)
open KT84.CutMark (cut)
open KT84.Surface
open KT84.Kernel (triangle output)

def lastSplit : Word → Option (Word × Visit)
  | [] => none
  | [a] => some ([],a)
  | z::t::w => (lastSplit (t::w)).map (fun (r,a) => (z::r,a))

theorem split_last (w : Word) (a : Visit) : lastSplit (w++[a])=some (w,a) := by
  induction w with
  | nil => rfl
  | cons b xs ih =>
    cases xs with
    | nil => rfl
    | cons c rest =>
      change ((lastSplit ((c::rest)++[a])).map (fun (r,x) => (b::r,x))) = _
      rw [ih] <;> rfl

def shadowB (a b : Visit) (w : Word) :=
  decide (a.name ≠ b.name) && (sides w a b).any (fun e =>
    decide ((e.1.name=a.name ∧ e.2.name=b.name) ∨ (e.1.name=b.name ∧ e.2.name=a.name)))

theorem shadow_witness {a b w} (s : Shadow a b w) : shadowB a b w=true := by
  obtain ⟨ne,e,mem,ends⟩ := s
  unfold shadowB
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true]
  exact ⟨ne,e,mem,ends⟩

structure Entry (rows : List Cell) where
  diag : Diagram
  evidence : Route rows diag

/-- A direct finite lookup checks both the stored address and the
    complete signed diagram comparison. The proposed output need not
    carry its own face table. -/
def direct (rows : List Cell) (x : Diagram) (j : Nat) (w : KT84.Equivalence.Witness) : Option (Entry rows) :=
  match hit : (rootCell::rows)[j]? with
  | none => none
  | some z =>
    if g : 84 ≤ crossings z.val ∧ KT84.Equivalence.compare x z.val w=true then
      some ⟨x,Or.inl ⟨z.val,⟨z.property,z,List.mem_of_getElem? hit,g.1,KT84.Kernel.same_refl _⟩,
        KT84.Equivalence.compare_sound g.2⟩⟩
    else none

/-- A verified raw deletion to a looked-up representative can be used
    for a folded triangle. Guarded validity is supplied at the real
    path endpoint by arrive and at the lower endpoint by the cell. -/
def folded (rows : List Cell) (x lower : Diagram) (j : Nat) (w : KT84.Equivalence.Witness)
    (step : Down x lower) : Option (Entry rows) :=
  match hit : (rootCell::rows)[j]? with
  | none => none
  | some z =>
    if g : crossings x=87 ∧ 84 ≤ crossings z.val ∧ KT84.Equivalence.compare lower z.val w=true then
      some ⟨x,Or.inr ⟨g.1,z.val,down_orbit (KT84.Kernel.same_refl _) (KT84.Equivalence.compare_sound g.2.2) step,
        ⟨z.property,z,List.mem_of_getElem? hit,g.2.1,KT84.Kernel.same_refl _⟩⟩⟩
    else none

def atCut (row : Cell) (k : Nat) (p h : Bool) (ys : List Diagram) : Bool :=
  let d := cut row.val k
  match decode d with
  | [] => false
  | b::t => match lastSplit t with
    | none => false
    | some (w,a) => !(shadowB a b w) || KT84.Side07.scan (mark d p h) ys

def shadowScan {rows : List Cell} (row : Cell) (cert : Nat → Bool → Bool → List (Entry rows)) : Bool :=
  (List.range (row.val.visits.length+1)).all (fun k => [false,true].all (fun p =>
    [false,true].all (fun h => atCut row k p h ((cert k p h).map Entry.diag))))

theorem complete {rows : List Cell} {row : Cell} {cert : Nat → Bool → Bool → List (Entry rows)}
    (checked : shadowScan row cert=true) : ShadowRows rows row := by
  intro k p h cap a b w word shadow P Q U good
  have mem (s : Bool) : s∈[false,true] := by cases s <;> simp
  have kIn : k∈List.range (row.val.visits.length+1) := List.mem_range.mpr (by omega)
  have atK := List.all_eq_true.mp checked k kIn
  have atP := List.all_eq_true.mp atK p (mem p)
  have done' := List.all_eq_true.mp atP h (mem h)
  have scan : KT84.Side07.scan (mark (cut row.val k) p h) ((cert k p h).map Entry.diag)=true := by
    simpa [atCut,word,old,split_last,shadow_witness shadow] using done'
  obtain ⟨entry,_,address⟩ := List.mem_map.mp (KT84.Side07.sound scan good)
  exact address ▸ entry.evidence

theorem examined {rows : List Cell} {row parent high : Cell}
    (idn : Same row.val parent.val) (stored : kept rows row.val) (rank : crossings row.val=86)
    (top : crossings high.val=87) (lower : KT84.Down08.Adequate rows (decode row.val))
    (short : KT84.AllKinkDown.Short rows) (sideMenu : KT84.StoredFold.StoredSide rows row.val)
    (exception : ShadowRows rows row) (up : relation.birth parent.val high.val) :
    Examined relation (kept rows) high.val := by
  have pRank := idn.2.symm.trans rank
  have kParent := KT84.Guarded.carry stored parent.property idn
  have dParent := (KT84.Down08.orbit idn.1).mp lower
  refine ⟨KT84.Reuse86.all_birth pRank top kParent dParent short up,?_⟩
  intro y move
  cases up.2.2 with
  | @one w i p h lo gap hi => exact side idn sideMenu exception rank p h lo hi move
  | @two w i g p h r lo gap hi =>
    have extent := hi.2
    rw [addII_length] at extent
    have base := lo.1.2
    omega

theorem recover {rows : List Cell} {row parent high : Cell}
    (idn : Same row.val parent.val) (stored : kept rows row.val) (rank : crossings row.val=86)
    (top : crossings high.val=87) (lower : KT84.Down08.Adequate rows (decode row.val))
    (short : KT84.AllKinkDown.Short rows) (sideMenu : KT84.StoredFold.StoredSide rows row.val)
    {cert : Nat → Bool → Bool → List (Entry rows)} (ok : shadowScan row cert=true)
    (back : relation.lower high.val parent.val) : Examined relation (kept rows) high.val :=
  examined idn stored rank top lower short sideMenu (complete ok) (relation.undo _ _ back)

#print axioms complete
#print axioms examined
#print axioms recover
end KT84.RIShell
