import Map23b
/- KT84 01-24. Actual high edge mates, written in old coordinates (0..3)
   or the two-crossing chart (4..11). -/
namespace KT84.Map23
open KamuiKnot.Sphere.LabelRotation KT84.Ports KT84.Ports19
set_option maxHeartbeats 3500000
def endpoint (s : Bool) : Nat → Nat
  | 0 => 4
  | 1 => if s then 11 else 7
  | 2 => 8
  | 3 => 11
  | 4 => 1
  | 5 => 6
  | 6 => 5
  | 7 => if s then 8 else 0
  | 8 => if s then 7 else 3
  | 9 => 10
  | 10 => 9
  | 11 => if s then 0 else 2
  | _ => 100

theorem step : ∀ p h r s : Bool, ∀ i : Fin 12,
    i.val < ports s ∨ 4 ≤ i.val →
    let t := endpoint s i
    (t < ports s ∧ next p h r s i = t) ∨
    (4 ≤ t ∧ t < 12 ∧ next p h r s i = spin p h r (t-4) ∧
      4 ≤ next p h r s i ∧ next p h r s i < 12) := by
  decide +kernel

theorem edge {n g i : Nat} (gn : g<n) (hi : i<12)
    (act : i < ports (decide (g=0)) ∨ 4 ≤ i) :
    let t := endpoint (decide (g=0)) i
    L n g i < 2*(n+4) ∧
    adjacent (2*(n+4)) (L n g i) =
    if t<4 then T g (adjacent (2*n) (B n g t)) else JF g (t-4) := by
  have casesI : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 := by omega
  by_cases eq : g=0 <;>
    rcases casesI with h|h|h|h|h|h|h|h|h|h|h|h <;>
    subst i <;> simp [eq,ports,L,endpoint,B,inner,old,adjacent] at act ⊢ <;>
    (repeat' first | omega | split)
#print axioms step
#print axioms edge
end KT84.Map23
