import Uniform90
import Upper88
import Unified90b
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open Cyclic88 Finset
noncomputable section
namespace Box90
set_option maxHeartbeats 3500000

structure Model (κ : Type*) where
  fieldOf : ℕ × ℕ → κ
  typeOK : κ → Prop
  disc : κ → ℝ
  heights : κ → Set ℝ

def admiss (x : ℕ × ℕ) : Prop :=
  0<x.1 ∧ 2∣x.1 ∧ 0<x.2 ∧ x.2%2=1 ∧ free (rad x)

def rootsFor (x : ℕ × ℕ) (R p s : ℝ) : Prop :=
  0<R ∧ R^2=(rad x:ℝ) ∧ 0≤p ∧ 0≤s ∧ p^2=R^2+x.1*R ∧ s^2=R^2-x.1*R

variable {κ : Type*}

structure LatticeData (m : Model κ) : Prop where
  kind : ∀ x, admiss x → m.typeOK (m.fieldOf x)
  same : ∀ x w, admiss x → admiss w → m.fieldOf x=m.fieldOf w → rad x=rad w
  index : ∀ x, admiss x → ∃ i : ℕ, 1 ≤ i ∧ i ≤ 256 ∧
    m.disc (m.fieldOf x)*(i:ℝ)^2=256*(rad x:ℝ)^3
  scaled : ∀ x, admiss x → ∀ R p s, rootsFor x R p s →
    ∀ h∈m.heights (m.fieldOf x), ∃ a b c d : ℤ,
      (c≠0 ∨ d≠0) ∧ h=measure4 R p s (a:ℝ) b c d
  integral : ∀ x, admiss x → ∀ R p s, rootsFor x R p s → ∀ a : ℕ,
    unitH (a+R+(p+s))*unitH (a-R+(s-p))*unitH (a+R-(p+s))*unitH (a-R-(s-p))
      ∈ m.heights (m.fieldOf x)

lemma real_roots {x : ℕ × ℕ} (e : admiss x) : ∃ R p s, rootsFor x R p s := by
  let B := (x.1:ℝ)
  let C := (x.2:ℝ)
  have b : 0<B := by unfold B; exact_mod_cast e.1
  have c : 0<C := by unfold C; exact_mod_cast e.2.2.1
  let R := Real.sqrt (B^2+C^2)
  have rp : 0<R := Real.sqrt_pos.mpr (by positivity)
  have dc : R^2=B^2+C^2 := Real.sq_sqrt (by positivity)
  have w : B≤R := by nlinarith
  refine ⟨R,Real.sqrt (R^2+B*R),Real.sqrt (R^2-B*R),rp,?_,
    Real.sqrt_nonneg _,Real.sqrt_nonneg _,Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by nlinarith)⟩
  unfold rad
  push_cast
  exact dc

theorem model_height {m : Model κ} (z : LatticeData m) {x : ℕ × ℕ}
    (e : admiss x) {R p s : ℝ} (roots : rootsFor x R p s) (sm : 64*(x.1:ℝ)^2≤R) :
    let H := sInf (m.heights (m.fieldOf x))
    R*x.1^2 ≤ 576*H ∧ H≤36*(R*x.1^2) := by
  have b : (1:ℝ)≤x.1 := by exact_mod_cast (show 1≤x.1 from e.1)
  have lo : ∀ h∈m.heights (m.fieldOf x), R*x.1^2/576 ≤ h := by
    intro h hh
    obtain ⟨a,b',c,d,non,rfl⟩ := z.scaled x e R p s roots h hh
    have hx : R*x.1^2 ≤ 576*measure4 R p s (a:ℝ) b' c d :=
      radicalHeight b sm roots.2.2.1 roots.2.2.2.1 roots.2.2.2.2.1 roots.2.2.2.2.2 (a:ℝ) non
    linarith
  have h := z.integral x e R p s roots ⌊R⌋₊
  have t := upperRadical b sm roots.2.2.1 roots.2.2.2.1 roots.2.2.2.2.1 roots.2.2.2.2.2
    (by linarith [Nat.lt_floor_add_one R]) (Nat.floor_le roots.1.le)
  have l := le_csInf ⟨_,h⟩ lo
  exact ⟨by linarith,(csInf_le ⟨_,lo⟩ h).trans t⟩

def constant : ℝ := 256*3^6

lemma disc_box {m : Model κ} (z : LatticeData m) {x : ℕ × ℕ} {y : ℝ}
    (e : admiss x) (_yp : 0<y) (lo : y^2<(rad x:ℝ)) (hi : (rad x:ℝ)≤(3*y)^2) :
    y^6 ≤ 256*m.disc (m.fieldOf x) ∧ m.disc (m.fieldOf x) ≤ constant*y^6 := by
  obtain ⟨i,ip,ib,h⟩ := z.index x e
  have h1 : (1:ℝ)≤(i:ℝ)^2 := by exact_mod_cast (show 1 ≤ i^2 by nlinarith)
  have h2 : (i:ℝ)^2≤256^2 := by exact_mod_cast Nat.pow_le_pow_left ib 2
  have rp : 0<(rad x:ℝ) := by linarith [sq_nonneg y]
  have dp := pos_of_mul_pos_left (h.symm ▸ (by positivity : (0:ℝ)<256*(rad x:ℝ)^3))
    (sq_nonneg (i:ℝ))
  have a := pow_le_pow_left₀ (sq_nonneg y) lo.le 3
  have b := pow_le_pow_left₀ rp.le hi 3
  unfold constant
  constructor
  · linarith only [a,h,mul_le_mul_of_nonneg_left h2 dp.le]
  · linarith only [b,h,mul_le_mul_of_nonneg_left h1 dp.le]

lemma rpow_box {y t D : ℝ} (hy : 1≤y) (ht : 0≤t) (ht' : t≤1)
    (lo : y^6 ≤ 256*D) (hi : D≤constant*y^6) :
    y^(6*t) ≤ 256*D^t ∧ D^t ≤ constant*y^(6*t) := by
  have yp : 0<y := by linarith
  have dp : 0<D := by linarith [show 0<y^6 by positivity]
  have cp : 1≤constant := by norm_num [constant]
  have eq : y^((6:ℝ)*t)=(y^6)^t := by simpa using Real.rpow_natCast_mul yp.le 6 t
  rw [eq]
  constructor
  · refine (Real.rpow_le_rpow (by positivity) lo ht).trans ?_
    rw [Real.mul_rpow (by norm_num) dp.le]
    exact mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤256) ht').trans (Real.rpow_one _).le)
      (by positivity)
  · refine (Real.rpow_le_rpow dp.le hi ht).trans ?_
    rw [Real.mul_rpow (by linarith : 0≤constant) (by positivity)]
    exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le cp ht').trans
      (Real.rpow_one _).le) (by positivity)

def target (m : Model κ) (Z t : ℝ) (i : κ) : Prop :=
  m.typeOK i ∧ m.disc i ≤ Z ∧
    (m.disc i)^t ≤ (constant*1024*576)*sInf (m.heights i) ∧
    sInf (m.heights i) ≤ (36*3*4*256)*(m.disc i)^t

lemma row {m : Model κ} (z : LatticeData m) {x : ℕ × ℕ} {y t u : ℝ}
    (hy : 1≤y) (ht : 1/6≤t) (ht' : t≤1/3) (hu : 1≤u)
    (ug : y^((6*t-1)/2) ≤ 32*u) (us : u≤y^((6*t-1)/2))
    (hx : valid u y x) (sm : 64*(x.1:ℝ)^2 ≤ (x.2:ℝ)) :
    target m (constant*y^6) t (m.fieldOf x) := by
  obtain ⟨b,b',even,c,c',odd,sq,l,h⟩ := hx
  have bp : (0:ℝ)<x.1 := by linarith
  have cp : (0:ℝ)<x.2 := by linarith
  have e : admiss x := ⟨by exact_mod_cast bp,even,by exact_mod_cast cp,odd,sq⟩
  have yp : 0<y := by linarith
  obtain ⟨dl,dh⟩ := disc_box z e yp l h
  obtain ⟨pl,ph⟩ := rpow_box hy (by linarith : 0≤t) (by linarith : t≤1) dl dh
  obtain ⟨R,p,s,v⟩ := real_roots e
  have rp := v.1
  have rl : (x.2:ℝ)≤R := by
    have hh := v.2.1
    unfold rad at hh;push_cast at hh
    nlinarith [sq_nonneg (x.1:ℝ)]
  have rh : R≤3*y := by nlinarith [v.2.1]
  obtain ⟨tl,th⟩ := model_height z e v (sm.trans rl)
  have eq : y^(6*t) = y*(y^((6*t-1)/2))^2 := by
    rw [←Real.rpow_mul_natCast yp.le]
    have he : 6*t = 1+((6*t-1)/2)*(↑(2:ℕ):ℝ) := by push_cast;ring
    conv_lhs => rw [he,Real.rpow_add yp,Real.rpow_one]
  have h1 := mul_le_mul (c.trans rl) (pow_le_pow_left₀
    (by positivity) (ug.trans (mul_le_mul_of_nonneg_left b (by norm_num))) 2)
      (sq_nonneg _) rp.le
  have h2 := mul_le_mul rh (pow_le_pow_left₀ bp.le (b'.trans
    (mul_le_mul_of_nonneg_left us (by norm_num))) 2) (sq_nonneg _) (by positivity)
  rw [eq] at pl ph
  refine ⟨z.kind x e,dh,?_,?_⟩
  · unfold constant at *
    linarith only [ph,h1,tl]
  · linarith only [pl,h2,th]

#print axioms real_roots
#print axioms model_height
#print axioms disc_box
#print axioms row
end Box90
