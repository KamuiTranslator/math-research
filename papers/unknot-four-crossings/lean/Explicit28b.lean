import Splice27
import RawCandidates
/- KT84 01-28. Transport a specified face table to an explicit cut.
   No existential choice of a possibly unrelated table. -/
namespace KT84.Explicit28
open H7.Raw H7.Raw.Local KT84.Surface KT84.Guarded KT84.Offsets KT84.CyclicPorts
open KT84.CutMark KT84.SphereTransport
open KamuiKnot.Sphere (check_sound incidenceOK FaceTable faceNext checkFaces)
open KamuiKnot.Sphere.LabelRotation (R)
set_option maxHeartbeats 4500000

theorem rotated {d : Diagram} {s : FaceTable} (v : Valid d)
    (check : KamuiKnot.Sphere.check (diagram d) s = true)
    (pos : 0 < crossings d) {i : Nat} (cap : i < d.visits.length) :
    KamuiKnot.Sphere.check (diagram (cut d i)) (s.map (List.map (T i (d.visits.length-i)))) = true := by
  let e := cut d i
  let j := d.visits.length-i
  let P := T i j
  let U := T j i
  have ld : d.visits.length=i+j := by dsimp [j]; omega
  have le : e.visits.length=i+j := by simp [e,cut,j];omega
  have inc := (check_sound _ _ check).1
  have sizeD := KT84.StoredFold.span v pos
  have card : (diagram e).cw.length = (diagram d).cw.length := rfl
  have width : 4*(diagram d).cw.length=2*(i+j) := by simp [diagram];unfold crossings at sizeD;omega
  have n : (diagram d).cw.length≠0 := by simpa [diagram,crossings] using Nat.ne_of_gt pos
  have size : (diagram e).visits.length=2*(diagram e).cw.length := by
    simp only [diagram,List.length_map,le]
    exact ld.symm.trans sizeD
  have inj (a b : Nat) (eq : P a=P b) : a=b := KamuiKnot.Sphere.LabelRotation.dart_injective (injective _ _) eq
  have inside (a : Nat) (ha : a<4*(diagram e).cw.length) : U a<4*(diagram d).cw.length := by
    rw [card,width,Nat.add_comm i j] at ha
    rw [width,Nat.add_comm i j]
    exact bounded ha
  have raw : KT84.LocalCarry.Data e := ⟨v.1,incidence d i (KT84.LocalInventory.of_valid v)⟩
  have ci := table (T:=P) (U:=U) s inc n raw.inventory card size inj (undoT _ _) inside
  have reg : KamuiKnot.Sphere.LabelRotation.Register (diagram d) (diagram e) (shift i j) id := by
    let a := (decode d).take i
    let b := (decode d).drop i
    have left : a.length=i := by simp [a,decode,Nat.min_eq_left (Nat.le_of_lt cap)]
    have right : b.length=j := by simp [b,decode,j]
    have src : decode d=a++b := (List.take_append_drop i _).symm
    have dst : decode e = (b++a).map (renamed id) := by
      rw [show decode e=b++a from decoded d i]
      have sameName : renamed id = id := by funext x; cases x; rfl
      simp [sameName]
    simpa only [left,right] using KT84.LocalCarry.register (KT84.LocalCarry.of_valid v) raw src dst
  have turns (a b : Nat) (fa : faceNext (diagram d) a = some b) : faceNext (diagram e) (P a)=some (P b) := by
    have ca := KT84.UndoSwap.port_bound fa
    let A : KT84.Ports.Port d := ⟨a,ca⟩
    have mate : KT84.Reverse.J d a < 2*(diagram d).visits.length := by simpa [diagram] using KT84.Ports.j_bound A
    have rot := KT84.LocalRotation.conjugate (KT84.LocalInventory.of_valid v) raw.inventory (injective _ _) reg mate
    rw [KT84.InverseFamily.face_rule d a ca] at fa
    rw [fa] at rot
    have moved : P a<2*e.visits.length := le.symm ▸ bounded (ld ▸ ca)
    rw [KT84.InverseFamily.face_rule e (P a) moved]
    change R (diagram e) (KT84.Reverse.J e (T i j a))=some (P b)
    rw [carry_mate ld le ca]
    exact rot
  have walks : checkFaces (faceNext (diagram d)) s=true := by
    simpa only [KamuiKnot.Sphere.check,inc,ite_true] using check
  have ok := KT84.FaceTableMap.faces turns s walks
  change KamuiKnot.Sphere.check (diagram e) (s.map (List.map P))=true
  simp [KamuiKnot.Sphere.check,ci,ok]
#print axioms rotated
end KT84.Explicit28
