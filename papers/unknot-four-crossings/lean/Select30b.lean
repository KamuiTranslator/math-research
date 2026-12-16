import Ports29c
import InsertFace
namespace KT84.Select30
open H7.Raw H7.Raw.Local KT84.Surface KT84.Guarded KT84.Ports29
open KamuiKnot.Sphere (FaceTable)
set_option maxRecDepth 18000
set_option maxHeartbeats 3500000

def Gate (s : FaceTable) (n i j : Nat) (p h r : Bool) : Prop :=
  (i=j ∧ r=true) ∨ ∃ w ∈ s, col n i j p h r ∈ w ∧ row n i j p h ∈ w

theorem required {d high : Cell} {s : FaceTable} (v : KamuiKnot.Sphere.check (diagram d.val) s = true)
    (pos : 0 < crossings d.val) {i j : Nat} (le : i≤j) (lt : j<d.val.visits.length)
    {p h r : Bool} (birth : View high.val (addII (decode d.val) (crossings d.val) i (j-i) p h r)) :
    Gate s d.val.visits.length i j p h r := by
  have hi : i<d.val.visits.length := by omega
  have rotated := KT84.Explicit28.rotated d.property v pos hi
  have ok := KT84.InsertFace.sorted (row:=d) (high:=high) p h r le lt birth _ rotated
  by_cases sp : i=j ∧ r=true
  · exact .inl sp
  right
  apply Classical.byContradiction
  intro none
  have neg := apart (s:=s) le lt sp (p:=p) (h:=h) (fun w hw a b => none ⟨w,hw,a,b⟩)
  have len : (KT84.CutMark.cut d.val i).visits.length=d.val.visits.length := by
    simp [KT84.CutMark.cut];omega
  rcases ok with ⟨z,tr⟩|⟨w,hw,a,b⟩
  · exact sp ⟨by omega,tr⟩
  rw [len] at a b
  exact neg w hw a b

def On (n i j : Nat) (p h r : Bool) (w : List Nat) :=
  w.contains (col n i j p h r) && w.contains (row n i j p h)

def select (s : FaceTable) (n i j : Nat) (p h r : Bool) : Bool :=
  if i=j then r else s.any (On n i j p h r)

theorem select_sound {d high : Cell} {s : FaceTable} (v : KamuiKnot.Sphere.check (diagram d.val) s = true)
    (pos : 0 < crossings d.val)
    (split : ∀ k < d.val.visits.length, ∀ w ∈ s, lr15 d.val.visits.length k false ∈ w →
       lr15 d.val.visits.length k true ∉ w)
    {i j : Nat} (le : i≤j) (lt : j<d.val.visits.length)
    {p h r : Bool} (birth : View high.val (addII (decode d.val) (crossings d.val) i (j-i) p h r)) :
    select s d.val.visits.length i j p h r = true := by
  have ok := required (d:=d) (high:=high) v pos le lt birth
  rcases ok with ⟨eq,hit⟩|⟨w,mem,a,b⟩
  · simp [select,eq,hit]
  by_cases eq : i=j
  · subst j
    simp only [col,row,ite_true] at a b
    exact (split i lt w mem a b).elim
  rw [select,ite_eq_right eq]
  exact List.any_eq_true.mpr ⟨w,mem,by simp [On,a,b]⟩

theorem d84_all {high : Cell} {i j : Nat} (le : i≤j) (lt : j<168)
    {p h r : Bool} (birth : View high.val (addII (decode d84) 84 i (j-i) p h r)) :
    select faces84 168 i j p h r = true :=
  select_sound (d:=rootCell) (high:=high) d84_check (by decide) KT84.Bad17.distinct le lt birth
#print axioms required
#print axioms select_sound
#print d84_all
#print axioms d84_all
end KT84.Select30
