-- Congruence on cube-coordinate lattice points.
import CheckThree

namespace Four
set_option autoImplicit false
set_option maxHeartbeats 2000000

structure Pt where
  x : Int
  y : Int
  z : Int

def H (n : Int) (u : Pt) : Prop :=
  u.x+u.y+u.z=0 ∧ -n ≤ u.x ∧ u.x ≤ n ∧ -n ≤ u.y ∧ u.y ≤ n ∧ -n ≤ u.z ∧ u.z ≤ n
def sqDist (a b : Pt) : Int :=
  (a.x-b.x)*(a.x-b.x)+(a.y-b.y)*(a.y-b.y)+(a.z-b.z)*(a.z-b.z)

-- The map is an involutive isometry of the ambient lattice, preserving H.
def MatchBy (n : Int) (f : Pt → Pt) (A B : Pt → Prop) : Prop :=
  (∀ u, f (f u)=u) ∧ (∀ u v, sqDist (f u) (f v)=sqDist u v) ∧
  (∀ u, H n u ↔ H n (f u)) ∧ (∀ u, A u ↔ B (f u))

def outerL (n p q : Int) (u : Pt) := H n u ∧ u.x ≤ p ∧ -p-q ≤ u.z
def outerR (n p q k : Int) (u : Pt) := H n u ∧ p+k ≤ u.x ∧ u.z ≤ -p-q-k

def W1 (n p q : Int) (u : Pt) := H n u ∧ q ≤ u.y ∧ u.z ≤ -p-q
def W2 (n p q : Int) (u : Pt) := H n u ∧ -p-q ≤ u.z ∧ u.x ≤ p
def W3 (n p q : Int) (u : Pt) := H n u ∧ p ≤ u.x ∧ u.y ≤ q

def swapXZ (u : Pt) : Pt := ⟨u.z,u.y,u.x⟩
def mirrorY (u : Pt) : Pt := ⟨-u.z,-u.y,-u.x⟩
def mirrorX (u : Pt) : Pt := ⟨-u.x,-u.z,-u.y⟩
def mirrorZ (u : Pt) : Pt := ⟨-u.y,-u.x,-u.z⟩

theorem outer_reflection (n p q k : Int) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hx : 1 ≤ n+p) (hy : 1 ≤ n+p+q) (hu : 1 ≤ n-p-k) (hv : 1 ≤ n-p-q-k)
    (hc : Close (phi n (n+p) (n+p+q)) (phi n (n-p-k) (n-p-q-k))) :
    MatchBy n swapXZ (outerL n p q) (outerR n p q k) := by
  have eq : k = -(2*p+q) := by
    apply Classical.byContradiction; intro ne
    exact two_y_out n _ _ hn hc ⟨p,q,k,hk,hx,hy,hu,hv,ne,rfl,rfl⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro u; rfl
  · intro u v; simp only [sqDist,swapXZ]; omega
  · intro u; simp only [H,swapXZ]; omega
  · intro u; simp only [outerL,outerR,H,swapXZ]; omega

theorem sector_reflections (n p q : Int) (hp : 0 ≤ p) (hq : 0 ≤ q) (hn : p+q<n) :
    (Close (F n q (-(p+q))) (F n p q) → MatchBy n mirrorY (W1 n p q) (W3 n p q)) ∧
    (Close (F n p q) (F n (-(p+q)) p) → MatchBy n mirrorX (W3 n p q) (W2 n p q)) ∧
    (Close (F n q (-(p+q))) (F n (-(p+q)) p) → MatchBy n mirrorZ (W1 n p q) (W2 n p q)) := by
  obtain ⟨e,f⟩ := wedge_gaps n p q hp hq hn
  have qgap : q=0 ∨ 2 ≤ q*(6*n-4*p-3*q) := by
    by_cases h : q=0
    · exact Or.inl h
    · have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ q by omega)
        (show 0 ≤ 6*n-4*p-3*q by omega)
      omega
  have pgap : p=0 ∨ 2 ≤ 2*p*(3*n+q) := by
    by_cases h : p=0
    · exact Or.inl h
    · have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ 2*p by omega)
        (show 0 ≤ 3*n+q by omega)
      omega
  have up : F n q (-(p+q)) ≤ F n p q := by
    rcases qgap with h|h
    · rw [h,Int.zero_mul] at e; subst q; omega
    · omega
  have down : F n p q ≤ F n (-(p+q)) p := by
    rcases pgap with h|h
    · subst p; rw [Int.mul_zero,Int.zero_mul] at f; omega
    · omega
  refine ⟨?_,?_,?_⟩
  · intro h; unfold Close at h
    have q0 : q=0 := by omega
    refine ⟨?_,?_,?_,?_⟩
    · intro u; simp [mirrorY]
    · intro u v; simp only [sqDist,mirrorY]; grind
    · intro u; simp only [H,mirrorY]; omega
    · intro u; simp only [W1,W3,H,mirrorY]; omega
  · intro h; unfold Close at h
    have p0 : p=0 := by omega
    refine ⟨?_,?_,?_,?_⟩
    · intro u; simp [mirrorX]
    · intro u v; simp only [sqDist,mirrorX]; grind
    · intro u; simp only [H,mirrorX]; omega
    · intro u; simp only [W3,W2,H,mirrorX]; omega
  · intro h; unfold Close at h
    have p0 : p=0 := by omega
    have q0 : q=0 := by omega
    refine ⟨?_,?_,?_,?_⟩
    · intro u; simp [mirrorZ]
    · intro u v; simp only [sqDist,mirrorZ]; grind
    · intro u; simp only [H,mirrorZ]; omega
    · intro u; simp only [W1,W2,H,mirrorZ]; omega

#print axioms Four.outer_reflection
#print axioms Four.sector_reflections
end Four
