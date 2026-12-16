import Insertion22
/- KT84 01-23. First pair begins the cut, the other follows g old visits.
   n counts old visits, not old crossings. -/
namespace KT84.Map23
open KamuiKnot.Sphere.LabelRotation KT84.Ports KT84.Ports19
set_option maxHeartbeats 4000000

def shift (g x : Nat) := if x<g then x+2 else x+4
def fresh (g x : Nat) := if x<2 then x else x+g
def T (g : Nat) := dartMap (shift g)
def JF (g : Nat) := dartMap (fresh g)
def B (n g : Nat) : Nat → Nat
  | 0 => 2*n-1
  | 1 => 0
  | 2 => 2*g-1
  | _ => 2*g
def L (n g i : Nat) := if i<4 then T g (B n g i) else JF g (i-4)

theorem shift_inj (g i j : Nat) (h : shift g i = shift g j) : i=j := by
  unfold shift at h
  split at h <;> split at h <;> omega
theorem fresh_inj (g i j : Nat) (h : fresh g i = fresh g j) : i=j := by
  unfold fresh at h
  split at h <;> split at h <;> omega
theorem old (g i : Nat) : T g i = if i<2*g then i+4 else i+8 := by
  unfold T dartMap shift
  split <;> split <;> omega
theorem inner (g i : Nat) : JF g i = if i<4 then i else i+2*g := by
  unfold JF dartMap fresh
  split <;> split <;> omega

theorem cover {n g x : Nat} (gn : g<n) (hx : x<2*(n+4)) :
    (∃ a < 2*n, T g a = x) ∨ (∃ i < 8, L n g (4+i) = x) := by
  by_cases h : x<4
  · right
    refine ⟨x,by omega,?_⟩
    rw [L,ite_eq_right (by omega),inner]; split <;> omega
  by_cases e : x<2*g+4
  · exact .inl ⟨x-4,by omega,by rw [old]; split <;> omega⟩
  by_cases k : x<2*g+8
  · right
    refine ⟨x-2*g,by omega,?_⟩
    rw [L,ite_eq_right (by omega),inner]
    split <;> omega
  exact .inl ⟨x-8,by omega,by rw [old]; split <;> omega⟩

theorem ordinary {n g x : Nat} (gn : g<n) (hx : x<2*n)
    (away : ∀ j < ports (decide (g=0)), x ≠ B n g j) :
    adjacent (2*(n+4)) (T g x) = T g (adjacent (2*n) x) := by
  have ha : x ≠ 2*n-1 := away 0 (by unfold ports; split <;> decide)
  have hb : x ≠ 0 := away 1 (by unfold ports; split <;> decide)
  have hc : x ≠ 2*g-1 := by
    by_cases e : g=0
    · simpa [e] using hb
    exact away 2 (by simp [ports,e])
  have hd : x ≠ 2*g := by
    by_cases e : g=0
    · simpa [e] using hb
    exact away 3 (by simp [ports,e])
  rw [old,old]
  unfold adjacent
  split <;> (repeat' first | omega | split)
#print axioms cover
#print axioms ordinary
end KT84.Map23
