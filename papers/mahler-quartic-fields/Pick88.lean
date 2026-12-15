import Choices88
namespace Cyclic88
set_option maxHeartbeats 4000000
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem scaledLine {w h T R E : F} (lead : 4≤w+h*(4*R-E))
    (pos : 4≤w+h*T) (neg : w-h*T≤ -4) :
    64*lineHeight R w h T E =
    (w+h*(4*R-E))*(h^2*T^2-w^2)*ht4 (w+h*E) := by
  have hi (u : F) (p : 4≤u) : ht4 u=u/4 := by
    unfold ht4
    rw [abs_of_nonneg (by linarith : 0≤u),max_eq_right (by linarith : 1≤u/4)]
  have lo (u : F) (p : u≤ -4) : ht4 u= -u/4 := by
    unfold ht4
    rw [abs_of_nonpos (by linarith : u≤0),max_eq_right (by linarith : 1≤ -u/4)]
  unfold lineHeight
  rw [hi _ lead, hi _ pos, lo _ neg]
  ring

theorem actualComparison {R B T D E h : F}
    (bp : 4096≤B) (rg : 64*B^2≤R)
    (h1 : 1≤h) (h2 : h≤2)
    (d : 0<D) (d' : 64*D≤1) (e : 0≤E) (e' : 3*E≤2*D)
    (t : B^2 ≤ 2*R*D) (lo : B≤T) (up : T≤2*B) :
    lineHeight R (4-h*D) h T E < lineHeight R (-h*D) h T E ∧
    lineHeight R (4-h*D) h T E < lineHeight R (-4-h*D) h T E := by
  let A := 4*h*R-h*(E+D)
  let Q := h^2*T^2-16-h^2*D^2
  let X := 8*h*D
  let g := h*(D-E)
  have h0 : 0<h := by linarith
  have r : 4096≤R := by nlinarith
  have rp : 0<R := by linarith
  have b : 0<B := by linarith
  have hd : h*D≤1/32 := by nlinarith
  have hd0 := mul_pos h0 d
  have gd : D≤3*g := by
    unfold g
    nlinarith only [e',mul_le_mul_of_nonneg_right h1 (show 0≤D-E by linarith)]
  have gs : g≤1 := by unfold g; nlinarith [mul_nonneg h0.le e]
  have hp : h*(4*R-E)≥3*R+1 := by
    nlinarith only [mul_le_mul_of_nonneg_right h1 (show 0≤4*R-E by linarith),r,e',d']
  have hp' : 3*R≤A := by unfold A; linarith
  have ht : B≤h*T := by nlinarith only [lo,mul_le_mul_of_nonneg_right h1 (show 0≤T by linarith)]
  have ht' : h*T≤4*B := by nlinarith only [mul_le_mul h2 up (show 0≤T by linarith) (by norm_num)]
  have q1 : Q+16≤16*B^2 := by
    unfold Q
    nlinarith only [mul_self_le_mul_self (by linarith : 0≤h*T) ht',sq_nonneg (h*D)]
  have x16 : X≤16*D := by unfold X; nlinarith
  have x1 : X≤1 := by linarith
  have q2 : B^2≤2*(Q-X) := by
    unfold Q
    have u := mul_self_le_mul_self hd0.le hd
    nlinarith only [mul_self_le_mul_self b.le ht,u,x1,bp]
  have small := compareZero (z:=B^2) rp hp' (by nlinarith) q1 x1
  have large := compareMinus (z:=B^2) (u:=A-4) (v:=Q-X)
    (by nlinarith) rp t d (by linarith) (by linarith) q2 x16 gd
  have L : ∀ w : F, -5≤w → w≤5 → 64*lineHeight R w h T E =
    (w+h*(4*R-E))*(h^2*T^2-w^2)*ht4 (w+h*E) := by
    intro w lw uw
    exact scaledLine (by linarith) (by linarith) (by linarith)
  have E0 (u : F) (p : -4≤u) (q : u≤4) : ht4 u = 1 := by
    have z := abs_le.mpr (show -4≤u ∧ u≤4 from ⟨p,q⟩)
    exact max_eq_left (by linarith)
  have Z : 64*lineHeight R (-h*D) h T E = A*(Q+16) := by
    rw [L _ (by linarith) (by linarith),E0 _ (by unfold g at gs; linarith) (by unfold g at gd; linarith)]
    unfold A Q
    ring
  have P : 64*lineHeight R (4-h*D) h T E = (A+4)*(Q+X) := by
    rw [L _ (by linarith) (by linarith),E0 _ (by unfold g at gs; linarith) (by unfold g at gd; linarith)]
    unfold A Q X
    ring
  have M : 64*lineHeight R (-4-h*D) h T E = (A-4)*(Q-X)*(1+g/4) := by
    have f : ht4 (-4-h*D+h*E) = 1+g/4 := by
      unfold ht4
      rw [show -4-h*D+h*E= -(4+g) by unfold g; ring, abs_neg,
        abs_of_nonneg (by linarith : 0≤4+g),max_eq_right (by linarith : 1≤(4+g)/4)]
      ring
    rw [L _ (by linarith) (by linarith),f]
    unfold A Q X
    ring
  constructor
  · linarith only [Z,P,small]
  · linarith only [M,P,large]
#print axioms actualComparison
end Cyclic88
