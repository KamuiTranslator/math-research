import Edge24
/- KT84 01-25. A tiny incidence table is only used to evaluate vertex
   rotation. No claim that the two-crossing chart closes on a sphere. -/
namespace KT84.Register25
open KamuiKnot.Sphere KamuiKnot.Sphere.LabelRotation KT84.Ports19 KT84.Map23
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

def tiny (p h r : Bool) : Diagram :=
  ⟨[⟨1,p⟩,⟨2,p⟩,⟨if r then 2 else 1,!p⟩,⟨if r then 1 else 2,!p⟩],[!h,h]⟩
def tabs : FaceTable := [[0],[1],[2],[3,4,5,6,7]]
theorem tiny_ok : ∀ p h r : Bool, incidenceOK (tiny p h r) tabs = true := by decide +kernel
theorem chart : ∀ p h r : Bool, ∀ i : Fin 8,
    R (tiny p h r) i = some (spin p h r i - 4) := by decide +kernel

theorem arrow (d : Diagram) {x : Nat} (hx : x<2*d.visits.length) :
    faceNext d x = R d (KT84.Ports.adjacent (2*d.visits.length) x) := by
  have bound : ¬x ≥ 2*d.visits.length := Nat.not_le_of_gt hx
  unfold faceNext
  simp only [ite_eq_right bound]
  unfold KT84.Ports.adjacent
  have j : (if x%2=1 then (x+1)%(2*d.visits.length) else
     (x+2*d.visits.length-1)%(2*d.visits.length)) =
     KT84.Ports.adjacent (2*d.visits.length) x :=
    by
      have e := KT84.Ports.j_formula (d:=⟨List.replicate d.visits.length 0,[]⟩)
        ⟨x,by simpa using hx⟩
      simpa only [KT84.Reverse.J,List.length_replicate] using e
  unfold KT84.Ports.adjacent at j
  simp only [R,lookup_index,slot,j]

#print axioms tiny_ok
#print axioms chart
#print axioms arrow
end KT84.Register25
