import Interface91
import BiReal91Base

/-! KAMUI-MAHLER-FULL-20261215-S91-R1. R3 §6, totally imaginary
biquadratic fields. Each height takes unscaled coordinates. -/
noncomputable section
namespace K91
set_option maxHeartbeats 1200000

/-- Height at a complex embedding with real and imaginary parts u, w. -/
def biComplexH (u w : ℝ) : ℝ := max 1 (Real.sqrt (u^2 + w^2))

/-- Product over four embeddings, ordered in conjugate pairs.
The real radical is y and the imaginary radical contributions are z and w. -/
def biPairedH (x y z w : ℝ) : ℝ :=
  biComplexH (x+y) (z+w) * biComplexH (x+y) (-(z+w)) *
  (biComplexH (x-y) (z-w) * biComplexH (x-y) (-(z-w)))

/-- Coordinates in 1, √(-l), √(-m), √(lm). -/
def negH (l v : ℕ) (a b c d : ℝ) : ℝ :=
  let m := (l:ℝ)*v^2+1
  biPairedH a (d * Real.sqrt ((l:ℝ)*m)) (b * Real.sqrt l) (c * Real.sqrt m)

/-- Coordinates in 1, √l, √(-m), √(-lm). -/
def mixedH (l v : ℕ) (a b c d : ℝ) : ℝ :=
  let m := (l:ℝ)*v^2+1
  biPairedH a (b * Real.sqrt l) (c * Real.sqrt m) (d * Real.sqrt ((l:ℝ)*m))

private theorem conj_pair (u w : ℝ) :
    biComplexH u w * biComplexH u (-w) = max 1 (u^2+w^2) := by
  unfold biComplexH
  rw [neg_sq, ← sq]
  have hs := Real.sq_sqrt (show 0 ≤ u^2+w^2 by positivity)
  have hn := Real.sqrt_nonneg (u^2+w^2)
  rcases le_total 1 (Real.sqrt (u^2+w^2)) with hx|hx
  · rw [max_eq_right hx, hs, max_eq_right (show 1 ≤ u^2+w^2 by nlinarith)]
  · rw [max_eq_left hx, max_eq_left (show u^2+w^2 ≤ 1 by nlinarith), one_pow]

theorem biPairedH_eq (x y z w : ℝ) :
    biPairedH x y z w = max 1 ((x+y)^2+(z+w)^2) * max 1 ((x-y)^2+(z-w)^2) := by
  rw [biPairedH, conj_pair, conj_pair]

/-- The product dominates the mean of the two squared moduli. -/
private theorem paired_lower (x y z w : ℝ) :
    x^2+y^2+z^2+w^2 ≤ biPairedH x y z w := by
  rw [biPairedH_eq]
  let p := (x+y)^2+(z+w)^2
  let q := (x-y)^2+(z-w)^2
  have pa : 1 ≤ max 1 p := le_max_left _ _
  have qa : 1 ≤ max 1 q := le_max_left _ _
  have pb : p ≤ max 1 p := le_max_right _ _
  have qb : q ≤ max 1 q := le_max_right _ _
  have hp := mul_le_mul_of_nonneg_left qa (show 0 ≤ max 1 p by linarith)
  have hq := mul_le_mul_of_nonneg_right pa (show 0 ≤ max 1 q by linarith)
  have e : p+q=2*(x^2+y^2+z^2+w^2) := by unfold p q; ring
  change _ ≤ max 1 p * max 1 q
  linarith only [hp,hq,pb,qb,e]

private theorem int_sq {z : ℤ} (hz : z ≠ 0) : 1 ≤ (z:ℝ)^2 := by
  have h : (0:ℤ) < z^2 := sq_pos_of_ne_zero hz
  exact_mod_cast (show (1:ℤ) ≤ z^2 by omega)

private theorem neg_coeff {l m : ℝ} (hl : 1 ≤ l) (hm : 0 ≤ m) (c d : ℤ)
    (nz : c ≠ 0 ∨ d ≠ 0) :
    m ≤ 16 * (((d:ℝ)/4 * Real.sqrt (l*m))^2 + ((c:ℝ)/4 * Real.sqrt m)^2) := by
  have hl' : 0 ≤ l := by linarith
  rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hl' hm), Real.sq_sqrt hm]
  rcases nz with hc|hd
  · linarith only [mul_le_mul_of_nonneg_right (int_sq hc) hm,
      mul_nonneg (sq_nonneg (d:ℝ)) (mul_nonneg hl' hm)]
  · linarith only [mul_le_mul_of_nonneg_right (int_sq hd) (mul_nonneg hl' hm),
      mul_le_mul_of_nonneg_right hl hm, mul_nonneg (sq_nonneg (c:ℝ)) hm]

theorem negLower16 {l v : ℕ} (h : BiOK l v) (a b c d : ℤ) (nz : c ≠ 0 ∨ d ≠ 0) :
    (l:ℝ)*v^2+1 ≤ 16 * negH l v (a/4) (b/4) (c/4) (d/4) := by
  let m := (l:ℝ)*v^2+1
  have hl : 1 ≤ (l:ℝ) := by exact_mod_cast (show 1 ≤ l by have := h.1; omega)
  have hm : 0 ≤ m := by unfold m; positivity
  unfold negH
  apply le_trans (neg_coeff hl hm c d nz)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_trans _ (paired_lower _ _ _ _)
  linarith only [sq_nonneg ((a:ℝ)/4),sq_nonneg ((b:ℝ)/4 * Real.sqrt l)]

theorem negLower {l v : ℕ} (h : BiOK l v) (a b c d : ℤ) (nz : c ≠ 0 ∨ d ≠ 0) :
    (l:ℝ)*v^2+1 ≤ 256 * negH l v (a/4) (b/4) (c/4) (d/4) := by
  linarith only [negLower16 h a b c d nz, show 0 ≤ (l:ℝ)*v^2+1 by positivity]

private theorem neg_gen {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x^2+1=y^2) : biPairedH 0 0 x y ≤ 4*y^2 := by
  have xy : x ≤ y := by nlinarith
  have small : (x-y)^2 ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left xy hx]
  rw [biPairedH_eq]
  simp only [zero_add,sub_zero,zero_pow (by decide : (2:ℕ) ≠ 0),max_eq_left small, mul_one]
  exact max_le (by nlinarith) (by nlinarith [sq_nonneg (x-y)])

theorem negUpper {l v : ℕ} (_h : BiOK l v) :
    negH l v 0 v 1 0 ≤ 256 * ((l:ℝ)*v^2+1) := by
  let m := (l:ℝ)*v^2+1
  have hm : 0 ≤ m := by unfold m; positivity
  have e : ((v:ℝ)*Real.sqrt l)^2 + 1 = (Real.sqrt m)^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ (l:ℝ)),Real.sq_sqrt hm]
    unfold m
    ring
  have b := neg_gen (by positivity) (Real.sqrt_nonneg _) e
  rw [Real.sq_sqrt hm] at b
  unfold negH
  simp only [zero_mul, one_mul]
  exact b.trans (mul_le_mul_of_nonneg_right (by norm_num) hm)

theorem mixedGen {l v : ℕ} (_h : BiOK l v) :
    mixedH l v 0 1 1 0 = ((l:ℝ)+((l:ℝ)*v^2+1))^2 := by
  have hl : 0 ≤ (l:ℝ) := by positivity
  have hm : 0 ≤ (l:ℝ)*v^2+1 := by positivity
  have he : 1 ≤ (l:ℝ)+((l:ℝ)*v^2+1) := by
    linarith only [hl,show 0 ≤ (l:ℝ)*v^2 by positivity]
  unfold mixedH
  simp only [zero_mul,one_mul,biPairedH_eq,zero_add,add_zero,sub_zero,zero_sub,neg_sq,
    Real.sq_sqrt hl,Real.sq_sqrt hm,max_eq_right he]
  exact (sq _).symm

theorem mixedUpper {l v : ℕ} (h : BiOK l v) :
    mixedH l v 0 1 1 0 ≤ 256 * ((l:ℝ)*v^2+1)^2 := by
  rw [mixedGen h]
  have hv : 2 ≤ (v:ℝ) := by exact_mod_cast h.2.1
  have hl : 0 ≤ (l:ℝ) := by positivity
  have b := mul_le_mul_of_nonneg_left (show 1 ≤ (v:ℝ)^2 by nlinarith) hl
  have e : (l:ℝ)+((l:ℝ)*v^2+1) ≤ 16*((l:ℝ)*v^2+1) := by linarith
  calc
    _ ≤ (16*((l:ℝ)*v^2+1))^2 := pow_le_pow_left₀ (by positivity) e _
    _ = _ := by ring

private theorem mixed_parts (x y z w : ℝ) :
    (z^2-w^2)^2 ≤ biPairedH x y z w := by
  rw [biPairedH_eq]
  calc
    _ = (z+w)^2 * (z-w)^2 := by ring
    _ ≤ _ := mul_le_mul
      ((le_add_of_nonneg_left (sq_nonneg (x+y))).trans (le_max_right _ _))
      ((le_add_of_nonneg_left (sq_nonneg (x-y))).trans (le_max_right _ _))
      (sq_nonneg _) ((show (0:ℝ) ≤ 1 by norm_num).trans (le_max_left _ _))

private theorem mixed_coeff {l m : ℝ} (hl : 0 ≤ l) (hm : 0 ≤ m) (c d : ℤ)
    (gap : 1 ≤ ((c:ℝ)^2-l*(d:ℝ)^2)^2) :
    m^2 ≤ 256 * (((c:ℝ)/4 * Real.sqrt m)^2 - ((d:ℝ)/4 * Real.sqrt (l*m))^2)^2 := by
  rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hl hm), Real.sq_sqrt hm]
  calc
    m^2 ≤ m^2 * ((c:ℝ)^2-l*(d:ℝ)^2)^2 := le_mul_of_one_le_right (sq_nonneg _) gap
    _ = _ := by ring

theorem mixedLower {l v : ℕ} (h : BiOK l v) (a b c d : ℤ) (nz : c ≠ 0 ∨ d ≠ 0) :
    ((l:ℝ)*v^2+1)^2 ≤ 256 * mixedH l v (a/4) (b/4) (c/4) (d/4) := by
  have hl : 1 < l := by have := h.1; omega
  have hn : c^2 ≠ (l:ℤ)*d^2 := by
    simpa only [Nat.cast_one,one_mul] using
      (brNe (a:=1) (by decide) hl h.2.2.2.2.1 (by simp) nz)
  have hg := int_sq (sub_ne_zero.mpr hn)
  push_cast at hg
  have hm : 0 ≤ (l:ℝ)*v^2+1 := by positivity
  unfold mixedH
  exact (mixed_coeff (by positivity) hm c d hg).trans
    (mul_le_mul_of_nonneg_left (mixed_parts _ _ _ _) (by norm_num))

#print axioms biPairedH_eq
#print axioms negLower16
#print axioms negLower
#print axioms negUpper
#print axioms mixedGen
#print axioms mixedLower
#print axioms mixedUpper
end K91
