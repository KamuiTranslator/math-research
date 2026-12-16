import RawCandidates
import Splice27

namespace KT84.InsertFace
open H7.Raw H7.Raw.Local KT84.Surface KT84.Guarded
open KT84.Peel (tag sign)
open KT84.FixedInsert (two tag_neg)
open KT84.Ports19 (u v)
open KT84.Map23 (B)
open KamuiKnot.Sphere (check FaceTable)

/-- The inserted signed Gauss record and the low-level port splice
    define the same surface diagram, including both rotation bits. -/
theorem geometry (d : Diagram) (g : Nat) (p h r : Bool) :
    diagram (two d 0 g p h r)=KT84.Splice27.add (diagram d) g p h r := by
  cases p <;> cases h <;> cases r <;>
    simp [two,KT84.Splice27.add,KT84.Register25.tiny,KamuiKnot.Sphere.LabelRotation.remap,
      diagram,crossings,tag_neg,KT84.Peel.tag_abs,KT84.Peel.tag_over,sign,List.map_take,List.map_drop]

def Fits (row : Diagram) (t : FaceTable) (g : Nat) (p h r : Bool) : Prop :=
  (g=0 ∧ r=true) ∨ ∃ w ∈ t,
    B row.visits.length g (u p h r (decide (g=0))) ∈ w ∧
    B row.visits.length g (v p h r (decide (g=0))) ∈ w

theorem face {row high : Cell} {g : Nat} (p h r : Bool) (gap : g<row.val.visits.length)
    (birth : View high.val (addII (decode row.val) (crossings row.val) 0 g p h r))
    (table : FaceTable) (low : check (diagram row.val) table=true) : Fits row.val table g p h r := by
  have idn := KT84.RawCandidates.same (row:=row) (high:=high) (i:=0) (j:=g) (Nat.zero_le _) p h r (by simpa using birth)
  have fixed := KT84.Representative.valid high.property idn (KT84.FixedInsert.signed row.property 0 g p h r)
    (KT84.FixedInsert.range (KT84.Inventory.labels row.property) 0 g p h r)
  obtain ⟨t,ok⟩ := fixed.2
  rw [geometry] at ok
  by_cases special : g=0 ∧ r=true
  · exact .inl special
  by_cases jointly : ∃ w ∈ table, B row.val.visits.length g (u p h r (decide (g=0)))∈w ∧
      B row.val.visits.length g (v p h r (decide (g=0)))∈w
  · exact .inr jointly
  exfalso
  apply KT84.Splice27.reject low (by simpa [diagram] using gap) (by simpa using special) _ t ok
  intro w mem a b
  apply jointly
  exact ⟨w,mem,by simpa [diagram] using a,by simpa [diagram] using b⟩

/-- The two sorted original gaps are cut at the first one. The face
    criterion holds for *any* checked face table of that cut, and all
    valid presentations of the high diagram. -/
theorem sorted {row high : Cell} {i j : Nat} (p h r : Bool) (order : i≤j) (gap : j<row.val.visits.length)
    (birth : View high.val (addII (decode row.val) (crossings row.val) i (j-i) p h r))
    (table : FaceTable) (low : check (diagram (KT84.CutMark.cut row.val i)) table=true) :
    Fits (KT84.CutMark.cut row.val i) table (j-i) p h r := by
  let d := KT84.CutMark.cut row.val i
  have len : d.visits.length=row.val.visits.length := by simp [d,KT84.CutMark.cut]; omega
  have good : Valid d := KT84.Representative.valid row.property (KT84.CutMark.same _ _) row.property.1
    (KT84.CutMark.valid_labels row.property i)
  have gap' : i+(j-i)<(decode row.val).length := by simp only [decode,List.length_map]; omega
  have cut := KT84.TwoBirth.front (n:=crossings row.val) (i:=i) (g:=j-i) (Or.inr gap') p h r
  have moved := KT84.MarkedDown.view_orbit cut birth
  rw [← KT84.CutMark.decoded] at moved
  exact face (row:=⟨d,good⟩) (high:=high) p h r (by change j-i<d.visits.length; omega) moved table low

#print axioms geometry
#print axioms face
#print axioms sorted
end KT84.InsertFace
