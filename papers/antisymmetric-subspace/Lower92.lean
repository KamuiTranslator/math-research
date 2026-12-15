import Recenter92
import Curve92
import Orbit92
import Depart92
import Perturb92
import Inject92
import Mask92
open Matrix
noncomputable section
namespace SC92
variable {A : Type} [Fintype A] [DecidableEq A]

theorem test_local (hm : 2 ≤ Fintype.card A) {L : ℝ} (hl : localBound A L) {T : Op A}
    (n : normal T) (pos : 0 < hs T) {b : ℝ} (hb : 0 < b) (test : allCtl T b) :
    hs T ≤ 8*L*b := by
  obtain ⟨_,r,rp,h⟩ := hl
  let a := min (r/(2*hs T)) ((1/16)/(hs T))
  obtain ⟨t,ht,ht',P,hp,err⟩ := curve n a (min b (hs T/4)) (by unfold a; positivity) (by positivity)
  have h1 := (lt_div_iff₀ (by positivity : 0<2*hs T)).mp (lt_of_lt_of_le ht' (min_le_left _ _))
  have h2 := (lt_div_iff₀ pos).mp (lt_of_lt_of_le ht' (min_le_right _ _))
  have e1 := err.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ht.le)
  have e2 := err.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) ht.le)
  rw [mul_comm b t] at e1
  have e' : hs ((P - p0 A) - (t:ℂ) • T) ≤ t * hs T / 4 := by linarith only [e2]
  have rad := perturb_radius ht e'
  obtain ⟨Q,hq,nq,eq,U,hu,d,minU⟩ := align hp (perturb ht hb test e1)
  have mu := minU 1 (by simp [unit])
  rw [orbit_one] at mu
  have close : hs (Q-p0 A)<r := by rw [d]; linarith only [rad,h1,mu]
  have up := h Q hq nq close _ eq
  rw [d] at up
  have lo := depart ht h2.le e' (orbit_quad hm n hu)
  apply le_of_mul_le_mul_left _ ht
  linarith only [lo,up]

theorem lower {m : ℕ} (hm : 8 ≤ m) {C : ℝ} (cp : 0<C) (k : KSZ C)
    {L:ℝ} (h : localBound (Fin m) L) :
    (m:ℝ) * Real.sqrt m / (2048*C) ≤ L := by
  obtain ⟨X,hx,bx⟩ := k m (by omega)
  obtain ⟨I,J,K,L',n,sz⟩ := mask_large hm X hx
  have mp : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
  have t := test_local (A:=Fin m) (by rw [Fintype.card_fin];omega) h n
    (lt_of_lt_of_le (by positivity) sz) (by positivity : (0:ℝ)<4*(C*Real.sqrt m))
    (mask_small X bx I J K L')
  have f := sz.trans t
  apply (div_le_iff₀ (by positivity : 0<2048*C)).mpr
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr mp)
  rw [mul_assoc (m:ℝ) (Real.sqrt m), ←sq, Real.sq_sqrt mp.le]
  linarith only [f]

#print axioms lower
end SC92
end
