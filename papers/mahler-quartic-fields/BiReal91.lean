import BiReal91Base

/-! S91 R1. Mahler R3 §6, totally real biquadratic families.
The arguments of lowH and highH are *unscaled* coordinates in the radical lattice.
Integer coordinates for 4β are divided by four before evaluating these functions. -/
noncomputable section
namespace K91
open Real

def brFactor (x : ℝ) : ℝ := max 1 |x|

/-- The embeddings preserve the product of the three radicals, hence the even flips. -/
def brH (a b c d : ℝ) : ℝ :=
  (brFactor (a+b+c+d) * brFactor (a+b-c-d)) *
  (brFactor (a-b+c-d) * brFactor (a-b-c+d))

def lowH (l v : ℕ) (a b c d : ℝ) : ℝ :=
  let m := (l:ℝ)*v^2+1
  brH a (b*sqrt (l*m)) (c*sqrt (l*(m+1))) (d*sqrt (m*(m+1)))

def highH (l v : ℕ) (a b c d : ℝ) : ℝ :=
  let m := (l:ℝ)*v^2+1
  brH a (b*sqrt l) (c*sqrt m) (d*sqrt (l*m))

private theorem brFactor_one (x : ℝ) : 1 ≤ brFactor x := le_max_left _ _
private theorem brFactor_zero (x : ℝ) : 0 ≤ brFactor x := zero_le_one.trans (brFactor_one x)

private theorem brPair (x y t : ℝ) (he : x-y = 2*t) :
    |t| ≤ brFactor x * brFactor y := by
  have hx : |x| ≤ brFactor x * brFactor y := calc
    |x| ≤ brFactor x := le_max_right _ _
    _ ≤ brFactor x * brFactor y := le_mul_of_one_le_right (brFactor_zero x) (brFactor_one y)
  have hy : |y| ≤ brFactor x * brFactor y := calc
    |y| ≤ brFactor y := le_max_right _ _
    _ ≤ brFactor x * brFactor y := le_mul_of_one_le_left (brFactor_zero y) (brFactor_one x)
  have h := abs_sub x y
  rw [he, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  linarith

/-- The lower bound from the two pairs agreeing on the first radical. -/
theorem brDifference (a b c d : ℝ) : |c^2-d^2| ≤ brH a b c d := by
  rw [show c^2-d^2=(c+d)*(c-d) by ring, abs_mul]
  exact mul_le_mul (brPair (a+b+c+d) (a+b-c-d) (c+d) (by ring))
    (brPair (a-b+c-d) (a-b-c+d) (c-d) (by ring)) (abs_nonneg _)
    (mul_nonneg (brFactor_zero _) (brFactor_zero _))

/-- A common positive radicand t gives a uniform t/16 lower bound. -/
theorem brLowerAux {i j : ℕ} (hi : 0 < i) (hj : 1 < j) (hf : Box90.free j)
    (hc : Nat.Coprime i j) {t : ℝ} (ht : 0 ≤ t) (a b : ℝ) (c d : ℤ)
    (nz : c ≠ 0 ∨ d ≠ 0) :
    t ≤ 16 * brH a b (c/4 * sqrt (i*t)) (d/4 * sqrt (j*t)) := by
  have ne := sub_ne_zero.mpr (brNe hi hj hf hc nz)
  have hl : (1:ℝ) ≤ |i*(c:ℝ)^2-j*(d:ℝ)^2| := by
    have h : (1:ℝ) ≤ ((|(i:ℤ)*c^2-(j:ℤ)*d^2|:ℤ):ℝ) := by exact_mod_cast Int.one_le_abs ne
    push_cast at h
    exact h
  have hh := brDifference a b (c/4 * sqrt (i*t)) (d/4 * sqrt (j*t))
  have he : ((c:ℝ)/4 * sqrt (i*t))^2 - ((d:ℝ)/4 * sqrt (j*t))^2 =
      t/16 * (i*(c:ℝ)^2-j*(d:ℝ)^2) := by
    rw [mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
    ring
  rw [he, abs_mul, abs_of_nonneg (show 0 ≤ t/16 by positivity)] at hh
  have hb := (le_mul_of_one_le_right (show 0 ≤ t/16 by positivity) hl).trans hh
  linarith

theorem lowLower {l v : ℕ} (h : BiOK l v) (a b c d : ℤ) (nz : c ≠ 0 ∨ d ≠ 0) :
    (l:ℝ)*v^2+1 ≤ 256 * lowH l v (a/4) (b/4) (c/4) (d/4) := by
  obtain ⟨hl,hv,_,_,_,hf,_,hc,_⟩ := h
  have hj : 1 < l*v^2+1 := by
    have : 0 < l*v^2 := by positivity
    omega
  have hh := brLowerAux (by omega : 0 < l) hj hf hc
    (by positivity : 0 ≤ (l:ℝ)*v^2+1+1)
    (a/4) (b/4*sqrt (l*((l:ℝ)*v^2+1))) c d nz
  push_cast at hh
  unfold lowH
  dsimp only
  linarith [show 0 ≤ (l:ℝ)*v^2 by positivity]

theorem highLower {l v : ℕ} (h : BiOK l v) (a b c d : ℤ) (nz : c ≠ 0 ∨ d ≠ 0) :
    (l:ℝ)*v^2+1 ≤ 256 * highH l v (a/4) (b/4) (c/4) (d/4) := by
  have hh := brLowerAux (by decide : 0 < 1) (by have := h.1; omega : 1 < l)
    h.2.2.2.2.1 (Nat.coprime_one_left l)
    (by positivity : 0 ≤ (l:ℝ)*v^2+1)
    (a/4) (b/4*sqrt l) c d nz
  simp only [Nat.cast_one, one_mul] at hh
  unfold highH
  dsimp only
  linarith [show 0 ≤ (l:ℝ)*v^2 by positivity]

#print axioms lowLower
#print axioms highLower

private theorem brCap {x u : ℝ} (hu : 1 ≤ u) (hl : -u ≤ x) (hr : x ≤ u) :
    brFactor x ≤ u := max_le hu (abs_le.mpr ⟨hl,hr⟩)

private theorem brMult {a b c d w x y z : ℝ}
    (ha : brFactor (a+b+c+d) ≤ w) (hb : brFactor (a+b-c-d) ≤ x)
    (hc : brFactor (a-b+c-d) ≤ y) (hd : brFactor (a-b-c+d) ≤ z) :
    brH a b c d ≤ w * x * (y * z) := by
  have h1 := mul_le_mul ha hb (brFactor_zero _) ((brFactor_zero _).trans ha)
  have h2 := mul_le_mul hc hd (brFactor_zero _) ((brFactor_zero _).trans hc)
  exact mul_le_mul h1 h2 (mul_nonneg (brFactor_zero _) (brFactor_zero _))
    ((mul_nonneg (brFactor_zero _) (brFactor_zero _)).trans h1)

private theorem brNear {m x : ℝ} (hm : 1 ≤ m) (hx : 0 ≤ x)
    (hl : m^2-m ≤ x^2) (hr : x^2 ≤ m^2+m) : m-1 ≤ x ∧ x ≤ m+1 :=
  ⟨(sq_le_sq₀ (by linarith : 0 ≤ m-1) hx).mp (by linarith),
    (sq_le_sq₀ hx (by linarith : 0 ≤ m+1)).mp (by linarith)⟩

private theorem brLowAux {m b c d : ℝ} (hm : 1 ≤ m)
    (hb : m-1 ≤ b ∧ b ≤ m+1) (hc : m-1 ≤ c ∧ c ≤ m+1)
    (hd : m-1 ≤ d ∧ d ≤ m+1) : brH m b c d ≤ 256 * m := by
  have h1 : brFactor (m+b+c+d) ≤ 7*m := by apply brCap <;> linarith
  have h2 : brFactor (m+b-c-d) ≤ 3 := by apply brCap <;> linarith
  have h3 : brFactor (m-b+c-d) ≤ 3 := by apply brCap <;> linarith
  have h4 : brFactor (m-b-c+d) ≤ 3 := by apply brCap <;> linarith
  exact (brMult h1 h2 h3 h4).trans (by linarith)

/-- The integral witness m + v√(ℓm) + v√(ℓn) + √(mn), where n = m+1. -/
theorem lowUpper {l v : ℕ} (_h : BiOK l v) :
    lowH l v ((l:ℝ)*v^2+1) v v 1 ≤ 256*((l:ℝ)*v^2+1) := by
  let m := (l:ℝ)*v^2+1
  have hm : 1 ≤ m := le_add_of_nonneg_left (by positivity)
  have hm0 : 0 < m := by linarith
  have h1 : ((v:ℝ)*sqrt (l*m))^2 = m^2-m := by
    rw [mul_pow, sq_sqrt (by positivity)]
    unfold m
    ring
  have h2 : ((v:ℝ)*sqrt (l*(m+1)))^2 = m^2-1 := by
    rw [mul_pow, sq_sqrt (by positivity)]
    unfold m
    ring
  have h3 : (sqrt (m*(m+1)))^2 = m^2+m := by
    rw [sq_sqrt (by positivity)]
    ring
  simp only [lowH, one_mul]
  apply brLowAux hm
  · apply brNear hm (by positivity) h1.ge
    linarith
  · apply brNear hm (by positivity) <;> linarith
  · apply brNear hm (by positivity) _ h3.le
    linarith

private theorem brHighAux {x y m : ℝ} (hm : 1 ≤ m) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ex : x^2 = m-1) (ey : y^2 = m) : brH 0 x y 0 ≤ 256*m := by
  have hxy : x ≤ y := (sq_le_sq₀ hx hy).mp (by linarith)
  have hy1 : 1 ≤ y := (sq_le_sq₀ zero_le_one hy).mp (by linarith)
  have hyx : y ≤ x+1 := (sq_le_sq₀ hy (by linarith : 0 ≤ x+1)).mp (by linarith)
  have h1 : brFactor (0+x+y+0) ≤ 2*y := by apply brCap <;> linarith
  have h2 : brFactor (0+x-y-0) ≤ 1 := by apply brCap <;> linarith
  have h3 : brFactor (0-x+y-0) ≤ 1 := by apply brCap <;> linarith
  have h4 : brFactor (0-x-y+0) ≤ 2*y := by apply brCap <;> linarith
  exact (brMult h1 h2 h3 h4).trans (by linarith)

/-- The integral witness v√ℓ + √m. -/
theorem highUpper {l v : ℕ} (_h : BiOK l v) :
    highH l v 0 v 1 0 ≤ 256*((l:ℝ)*v^2+1) := by
  simp only [highH, one_mul, zero_mul]
  apply brHighAux (le_add_of_nonneg_left (by positivity)) (by positivity) (by positivity)
  · rw [mul_pow, sq_sqrt (by positivity)]
    ring
  · exact sq_sqrt (by positivity)

#print axioms lowUpper
#print axioms highUpper
end K91
