import Std
namespace Four
set_option autoImplicit false
set_option maxHeartbeats 1800000

def near (n a : Int) : Prop := 2*a = 3*n*n-1 ∨ 2*a = 3*n*n+1

theorem close {n a b : Int} (ha : near n a) (hb : near n b) :
    a-b ≤ 1 ∧ b-a ≤ 1 := by unfold near at *; omega

theorem sqmono (x y : Int) (hx : 0 ≤ x) (h : x ≤ y) : x*x ≤ y*y := by
  have p := Int.mul_nonneg (show 0 ≤ y-x by omega) (show 0 ≤ y+x by omega)
  have e : (y-x)*(y+x)=y*y-x*x := by grind
  omega

-- The three corner heights a,b,c sum to s.  The side being cut off
-- at height a is clipped by a triangle of side n-s+c (cyclic order).
def wing (n s a c : Int) : Int :=
  (2*n-a)*(2*n-a)-n*n-(n-s+c)*(n-s+c)

theorem wing_separation (n s m M u v : Int)
    (hn : 1 ≤ n) (hm : s-n < m) (hd : m < M) (hs : m+M ≤ s)
    (hu : m ≤ u ∧ u ≤ M) (hv : m ≤ v ∧ v ≤ M) :
    2*n ≤ wing n s m u - wing n s M v := by
  have a := sqmono (n-s+u) (n-s+M) (by omega) (by omega)
  have b := sqmono (n-s+m) (n-s+v) (by omega) (by omega)
  have c := Int.mul_nonneg (show 0 ≤ M-m-1 by omega)
       (show 0 ≤ 2*n+2*(s-m-M) by omega)
  have d : (2*n-m)*(2*n-m)-(2*n-M)*(2*n-M)
        - ((n-s+M)*(n-s+M)-(n-s+m)*(n-s+m)) =
      (M-m-1)*(2*n+2*(s-m-M)) + 2*n+2*(s-m-M) := by grind
  unfold wing
  omega

theorem no_pinwheel (n s a b c : Int) (hn : 1 ≤ n)
    (spos : 0 < s) (hs : a+b+c=s) (ha : s-n < a) (hb : s-n < b) (hc : s-n < c)
    (ht : near n (s*s))
    (h1 : near n (wing n s a c)) (h2 : near n (wing n s b a))
    (h3 : near n (wing n s c b)) : False := by
  have ns : n ≤ s := by
    apply Int.le_of_not_gt
    intro bad
    have f := sqmono s (n-1) (by omega) (by omega)
    have e : (n-1)*(n-1) = n*n-2*n+1 := by grind
    have e' : 3*n*n=3*(n*n) := by grind
    have z' := Int.mul_nonneg (show 0 ≤ n by omega) (show 0 ≤ n by omega)
    unfold near at ht
    omega
  have sep : ∀ m M u v : Int, s-n < m → m < M → m+M ≤ s →
        m ≤ u → u ≤ M → m ≤ v → v ≤ M →
        near n (wing n s m u) → near n (wing n s M v) → False := by
    intro m M u v h d e f g i j x y
    have := wing_separation n s m M u v hn h d e ⟨f,g⟩ ⟨i,j⟩
    have := (close x y).1
    omega
  by_cases he : a=b ∧ b=c
  · have e : s=3*a := by omega
    have f : s*s=3*(3*a*a) := by rw [e]; grind
    have g : 3*n*n=3*(n*n) := by grind
    unfold near at ht
    omega
  have ord : (a≤b ∧ b≤c) ∨ (a≤c ∧ c≤b) ∨ (b≤a ∧ a≤c) ∨
     (b≤c ∧ c≤a) ∨ (c≤a ∧ a≤b) ∨ (c≤b ∧ b≤a) := by omega
  rcases ord with h|h|h|h|h|h
  · exact sep a c c b ha (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h1 h3
  · exact sep a b c a ha (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h1 h2
  · exact sep b c a b hb (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h2 h3
  · exact sep b a a c hb (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h2 h1
  · exact sep c b b a hc (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h3 h2
  · exact sep c a b c hc (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h3 h1
#print axioms no_pinwheel
end Four

