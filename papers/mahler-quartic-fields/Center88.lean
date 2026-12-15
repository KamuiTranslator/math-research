import Comp88
namespace Cyclic88
set_option maxHeartbeats 3200000
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem sideControl {w X z : F} (b : 4096 ≤ z) (t : z≤X) :
    let W := 16*ht4 (w-X)*ht4 (w+X)
    z*(z-|w|)≤W ∧ 4*(z+|w|)≤W := by
  have zp : 0<z := by linarith
  dsimp
  have mn (x : F) : 1≤ht4 x := le_max_left _ _
  have ab (x : F) : |x|≤4*ht4 x := by
    have h : |x|/4 ≤ ht4 x := le_max_right _ _
    linarith
  have aux {u v : F} (far : z+|w|≤|u|) (near : z-|w|≤|v|) :
      z*(z-|w|)≤16*ht4 v*ht4 u ∧ 4*(z+|w|)≤16*ht4 v*ht4 u := by
    have h1 := ab u
    have h2 := ab v
    have l : z≤4*ht4 u := by linarith [abs_nonneg w]
    have m : 0≤ht4 v := by linarith [mn v]
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_right l m,
        mul_le_mul_of_nonneg_left (near.trans h2) zp.le]
    · nlinarith only [far,h1,mul_le_mul_of_nonneg_right (mn v) (show 0≤ht4 u by linarith)]
  rcases le_total 0 w with a|a
  · apply aux
    · rw [abs_of_nonneg a]
      exact le_trans (by linarith) (le_abs_self _)
    · rw [abs_of_nonneg a]
      exact le_trans (by linarith) (neg_le_abs _)
  · rw [show 16*ht4 (w-X)*ht4 (w+X) = 16*ht4 (w+X)*ht4 (w-X) by ring]
    apply aux
    · rw [abs_of_nonpos a]
      exact le_trans (by linarith) (neg_le_abs _)
    · rw [abs_of_nonpos a]
      exact le_trans (by linarith) (le_abs_self _)

theorem selectCenter {w z L W k h : F}
    (z0 : 4096 ≤ z) (h0 : 1≤h) (hk : h=k ∨ 2*h≤k)
    (a : z*(z-w)≤W) (b : 4*(z+w)≤W)
    (e : w≤4*L+z/1000) (l : 1≤L)
    (p : 19*k^3*(W*L)≤22*h^3*z^2) :
    k=h ∧ 4*L<5 := by
  have zp : 0<z := by linarith
  have hp : 0<h := by linarith
  have k0 : h≤k := by rcases hk with x|x <;> linarith
  have k3 : h^3 ≤ k^3 := pow_le_pow_left₀ hp.le k0 _
  have wp : 0≤W := by
    by_cases w0 : w≤z
    · exact le_trans (mul_nonneg zp.le (sub_nonneg.mpr w0)) a
    · linarith
  have lp : 0≤L := by linarith
  have wl := mul_nonneg wp lp
  have m : 19*(W*L) ≤ 22*z^2 := by
    apply le_of_mul_le_mul_left _ (show 0<h^3 by positivity)
    nlinarith only [p,mul_le_mul_of_nonneg_right k3 wl]
  have cut : 32*w<z := by
    by_contra! j
    by_cases al : 10*w ≤ 9*z
    · have ll : 20≤L := by linarith
      have aa : z^2≤10*W := by nlinarith only [a,mul_le_mul_of_nonneg_left al zp.le]
      nlinarith only [aa,m,mul_le_mul_of_nonneg_left ll wp, sq_pos_of_pos zp]
    · have w1 : 7*z≤W := by linarith
      have l1 : z≤5*L := by linarith
      nlinarith only [m,mul_le_mul w1 l1 zp.le wp,sq_pos_of_pos zp]
  have strong : 31*z^2 ≤ 32*W := by
    nlinarith only [a,mul_le_mul_of_nonneg_left cut.le zp.le]
  constructor
  · rcases hk with x|x
    · exact x.symm
    · have q := pow_le_pow_left₀ (by positivity : 0≤2*h) x 3
      have q' : 19*8*(W*L) ≤ 22*z^2 := by
        apply le_of_mul_le_mul_left _ (show 0<h^3 by positivity)
        nlinarith only [p,mul_le_mul_of_nonneg_right q wl]
      nlinarith only [q',strong,mul_le_mul_of_nonneg_left l wp,sq_pos_of_pos zp]
  · by_contra! no
    nlinarith only [m,strong,mul_le_mul_of_nonneg_left no wp,sq_pos_of_pos zp]
#print axioms sideControl
#print axioms selectCenter
end Cyclic88
