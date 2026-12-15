import Tight88
namespace Cyclic88
set_option maxHeartbeats 2500000
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

def lineHeight (R w k T E : F) :=
  ht4 (w+k*(4*R-E))*ht4 (w-k*T)*ht4 (w+k*E)*ht4 (w+k*T)

-- h = 1 or 2. At j=0 the explicit integral comparison element has w=-h*(R-C).
theorem competitor {R B T E h D : F} (b : 64≤B) (rg : 64*B^2≤R)
    (l : 1≤h) (u : h≤2) (d : 0≤D) (d' : 64*D≤1)
    (e : 0≤E) (e' : E≤D)
    (rad : (2*R-E)*T=2*B*R) :
    160 * lineHeight R (-h*D) h T E ≤ 11*h^3*(R*B^2) ∧
    8 * lineHeight R (-h*D) h T E ≤ 5*(R*B^2) := by
  have r : 64≤R := by nlinarith
  have hp : 0<h := by linarith
  have bp : 0<B := by linarith
  have rp : 0<R := by linarith
  have sp : 0<2*R-E := by linarith
  have t : 0<T := pos_of_mul_pos_right (by rw [rad]; positivity) sp.le
  have tu : 100*T ≤ 101*B := by
    apply le_of_mul_le_mul_left _ sp
    nlinarith only [rad,mul_le_mul_of_nonneg_right (show 101*E≤2*R by linarith) bp.le]
  have a : ht4 (-h*D+h*(4*R-E))≤h*R := by
    refine max_le (one_le_mul_of_one_le_of_one_le l (by linarith)) ?_
    apply (div_le_iff₀ (by norm_num : (0:F)<4)).mpr
    apply abs_le.mpr
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_left (show D+E≤8*R by linarith) hp.le]
    · nlinarith only [mul_nonneg hp.le d, mul_nonneg hp.le e]
  have b1 : 1 ≤ 26*(h*B)/100 := by nlinarith only [b,mul_le_mul_of_nonneg_right l bp.le]
  have sides {y : F} (m : -T-D≤y) (n : y≤T+D) : ht4 (h*y)≤26*(h*B)/100 := by
    refine max_le b1 ?_
    rw [abs_mul,abs_of_pos hp]
    have y1 := abs_le.mpr (show -(T+D)≤y ∧ y≤T+D by constructor <;> linarith)
    nlinarith only [mul_le_mul_of_nonneg_left (show 100*|y| ≤ 104*B by linarith) hp.le]
  have a1 := sides (y:=-D-T) (by linarith) (by linarith)
  have a2 := sides (y:=-D+T) (by linarith) (by linarith)
  rw [show h*(-D-T)= -h*D-h*T by ring] at a1
  rw [show h*(-D+T)= -h*D+h*T by ring] at a2
  have m : ht4 (-h*D+h*E)≤1 := by
    refine max_le le_rfl ?_
    apply (div_le_iff₀ (by norm_num : (0:F)<4)).mpr
    exact abs_le.mpr ⟨by nlinarith [mul_le_mul_of_nonneg_right u d],by nlinarith⟩
  have np (x : F) : 0 ≤ ht4 x := le_trans (by norm_num : (0:F)≤1) (le_max_left _ _)
  have prod := mul_le_mul (mul_le_mul (mul_le_mul a a1 (np _) (by positivity))
    m (np _) (by positivity)) a2 (np _) (by positivity)
  unfold lineHeight
  have h3 : h^3≤8 := by nlinarith [mul_le_mul_of_nonneg_right u (sq_nonneg h)]
  constructor
  · nlinarith only [prod, show 0<h^3*(R*B^2) by positivity]
  · nlinarith only [prod,mul_le_mul_of_nonneg_right h3 (show 0≤R*B^2 by positivity),
      show 0<R*B^2 by positivity]
#print axioms competitor
#check competitor
end Cyclic88
