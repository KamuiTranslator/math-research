import FourSpec
namespace Four
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem two_levels (n a b c d : Int) (h : DefectOne n a b c d) :
    3*(n*n)%2 = 1 ∧ Near n a ∧ Near n b ∧ Near n c ∧ Near n d ∧ Close a b := by
  obtain ⟨sum,diff⟩ := h
  generalize h1 : max (max a b) (max c d) = u at diff
  generalize h2 : min (min a b) (min c d) = l at diff
  have hi : (a ≤ u ∧ b ≤ u) ∧ (c ≤ u ∧ d ≤ u) := by
    rw [← Int.max_le,← Int.max_le,← Int.max_le,h1]
    exact Int.le_refl _
  have lo : (l ≤ a ∧ l ≤ b) ∧ (l ≤ c ∧ l ≤ d) := by
    rw [← Int.le_min,← Int.le_min,← Int.le_min,h2]
    exact Int.le_refl _
  have hi' : a=u ∨ b=u ∨ c=u ∨ d=u := by
    clear h2
    simp only [Int.max_def] at h1
    grind
  have lo' : a=l ∨ b=l ∨ c=l ∨ d=l := by
    clear h1
    simp only [Int.min_def] at h2
    grind
  clear h1 h2
  have above : 4*l < 6*(n*n) := by omega
  have below : 6*(n*n) < 4*u := by omega
  clear hi' lo'
  unfold Near Close
  omega

theorem order_one (a b c d : Int) (h : DefectOne 1 a b c d) :
    (a=1 ∧ b=1) ∨ (a=1 ∧ c=1) ∨ (a=1 ∧ d=1) ∨
    (b=1 ∧ c=1) ∨ (b=1 ∧ d=1) ∨ (c=1 ∧ d=1) := by
  obtain ⟨_,ha,hb,hc,hd,_⟩ := two_levels 1 a b c d h
  obtain ⟨s,_⟩ := h
  unfold Near at ha hb hc hd
  rcases ha with e|e <;> rcases hb with f|f <;> rcases hc with g|g <;>
    rcases hd with j|j <;> grind (splits := 20)


theorem sq (a b : Int) (ha : 0 ≤ a) (hab : a ≤ b) : a*a ≤ b*b := by
  have h := Int.mul_nonneg (show 0 ≤ b-a by omega) (show 0 ≤ b+a by omega)
  have e : (b-a)*(b+a)=b*b-a*a := by grind
  omega

theorem strip (n x : Int) : ¬ Near n (x*x-n*n) := by
  have r : (x*x)%5=0 ∨ (x*x)%5=1 ∨ (x*x)%5=4 := by
    rw [Int.mul_emod x x 5]
    have : x%5=0 ∨ x%5=1 ∨ x%5=2 ∨ x%5=3 ∨ x%5=4 := by omega
    rcases this with h|h|h|h|h <;> rw [h] <;> decide
  unfold Near
  rcases r with r|r|r <;> omega

theorem half_cut (n a : Int) (hn : 2 ≤ n) (ha : Near n a) : ¬ HalfCut n a := by
  intro h
  rcases h with ⟨c,_,_,eq⟩|⟨c,_,_,eq⟩|⟨c,hc,cl,eq⟩
  · subst a
    exact strip n (2*n-c) ha
  · have e : 2*a-3*(n*n) = n*(n+4*c) := by rw [eq]; grind
    have hh : n+4*c ≤ -1 ∨ n+4*c=0 ∨ 1 ≤ n+4*c := by omega
    unfold Near at ha
    rcases hh with neg|zero|pos
    · have := Int.mul_le_mul_of_nonneg_left neg (show 0 ≤ n by omega)
      omega
    · rw [zero,Int.mul_zero] at e
      omega
    · have := Int.mul_le_mul_of_nonneg_left pos (show 0 ≤ n by omega)
      omega
  · have h' := sq (n-c) n (by omega) (by omega)
    have h2 := sq 2 n (by omega) hn
    unfold Near at ha
    omega

theorem central (n a b h : Int) (hn : 2 ≤ n) (ha : Near n a) (hb : Near n b)
    (h0 : 0 ≤ h) (h1 : h < n) (eq : a+b=(2*n-h)*(2*n-h)-n*n) : h=0 := by
  by_cases hz : h=0
  · exact hz
  have w := Int.mul_nonneg (show 0 ≤ h-1 by omega) (show 0 ≤ 4*n-h by omega)
  have e : a+b = 3*(n*n)-(h-1)*(4*n-h)-(4*n-h) := by rw [eq]; grind
  unfold Near at *
  omega

theorem chord_out (n a b : Int) (hn : 2 ≤ n) (ha : Near n a) (hb : Near n b) :
    ¬ Chord n a b := by
  intro h
  rcases h with ⟨m,h0,h1,eq|eq⟩|⟨t,h0,h1,eq,half⟩
  · subst a
    exact strip n (n+m) ha
  · have le := sq (n+m) (2*n) (by omega) (by omega)
    have e : 2*n*(2*n)=4*(n*n) := by grind
    have h2 := sq 2 n (by omega) hn
    unfold Near at ha
    omega
  · exact half_cut n a hn ha (half (central n a b t hn ha hb h0 h1 eq))
end Four
