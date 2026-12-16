import FixedInsert
import Bad17

namespace KT84.RawCandidates
open H7.Raw H7.Raw.Local KT84.Surface KT84.Guarded
open KT84.FixedInsert (two mask)

/-- A candidate of the actual operator used in the short/top tables,
    including its own constructed validity proof. -/
def Enumerated (row high : Diagram) := ∃ (i j t : Nat) (fixed : Diagram),
  i≤j ∧ j<row.visits.length ∧ t<8 ∧ KT84.Tree02.put row ⟨2,i,j,t⟩=some fixed ∧
  Valid fixed ∧ Same high fixed

theorem same {row high : Cell} {i j : Nat} (ordered : i≤j) (p h r : Bool)
    (view : View high.val (addII (decode row.val) (crossings row.val) i (j-i) p h r)) :
    Same high.val (two row.val i j p h r) := by
  have decoded := KT84.FixedInsert.decoded row.val ordered p h r (KT84.Inventory.labels row.property)
  have size := view.2
  rw [addII_length] at size
  have count : (decode row.val).length = 2*crossings row.val := by
    by_cases zero : crossings row.val=0
    · obtain ⟨t,ck⟩ := row.property.2
      have inc := (KamuiKnot.Sphere.check_sound _ _ ck).1
      have no : (diagram row.val).cw.length=0 := by simpa [diagram,crossings] using zero
      simp [KamuiKnot.Sphere.incidenceOK,no] at inc
      have nv : row.val.visits.length=0 := by simpa only [diagram,List.length_map,List.length_nil] using congrArg List.length inc.1
      simp [decode,nv,zero]
    · simpa [decode] using KT84.StoredFold.span row.property (by omega)
  refine ⟨?_,?_⟩
  · rw [decoded]; exact view.1
  · have cost : crossings (two row.val i j p h r)=crossings row.val+2 := by simp [two,crossings]
    omega

theorem all {row parent high : Cell} (idn : Same row.val parent.val) (positive : 0<row.val.visits.length)
    (cap : crossings row.val+2≤87) {w : Word} {i g : Nat} (p h r : Bool)
    (base : Base parent.val w) (site : Gap (i+g) w) (birth : View high.val (addII w (crossings parent.val) i g p h r)) :
    Enumerated row.val high.val := by
  obtain ⟨I,J,P,H,R,order,atJ,view⟩ := KT84.SortedMenu.all idn positive p h r base site birth
  have inside : J<row.val.visits.length := by simpa [decode] using atJ
  have eq := same (row:=row) (high:=high) order P H R view
  have fixed := KT84.Representative.valid high.property eq (KT84.FixedInsert.signed row.property I J P H R)
    (KT84.FixedInsert.range (KT84.Inventory.labels row.property) I J P H R)
  exact ⟨I,J,mask P H R,two row.val I J P H R,order,inside,
    by cases P <;> cases H <;> cases R <;> decide,KT84.FixedInsert.put row.val P H R order inside cap,fixed,eq⟩

/-- Address (0,0,0) at the fixed input is excluded in every
    presentation, reusing the NCP Bad17 negative face certificate. -/
theorem reject_root {high : Cell} :
    ¬View high.val (addII (decode d84) 84 0 0 true true false) := by
  intro view
  have eq := same (row:=rootCell) (high:=high) (i:=0) (j:=0) (by decide) true true false view
  have neg : ¬Valid (two d84 0 0 true true false) := KT84.Bad17.negative
  exact (KT84.Representative.reject (KT84.FixedInsert.signed rootCell.property 0 0 true true false)
    (KT84.FixedInsert.range (KT84.Inventory.labels rootCell.property) 0 0 true true false) neg eq) high.property

#print axioms all
#print axioms reject_root
end KT84.RawCandidates
