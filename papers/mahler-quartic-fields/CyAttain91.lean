import CyLink91

/-! KAMUI-MAHLER-FULL-20261215-S91-R1. Actual minima, C = 1.
    Below any fixed height all four integral coefficients lie in a finite box.
    This works for both signs of A and needs no moving-window hypothesis. -/
noncomputable section
namespace K91
open Cyclic88 Finset
set_option maxHeartbeats 1600000

private theorem cyFactorCaps91 {A B C D T : ℝ}
    (a : 1 ≤ A) (b : 1 ≤ B) (c : 1 ≤ C) (d : 1 ≤ D)
    (ht : A*B*C*D ≤ T) : 1 ≤ T ∧ A ≤ T ∧ B ≤ T ∧ C ≤ T ∧ D ≤ T := by
  have ab := one_le_mul_of_one_le_of_one_le a b
  have abc := one_le_mul_of_one_le_of_one_le ab c
  have u := (le_mul_of_one_le_right (zero_le_one.trans abc) d).trans ht
  have v := (le_mul_of_one_le_right (zero_le_one.trans ab) c).trans u
  exact ⟨abc.trans u,(le_mul_of_one_le_right (zero_le_one.trans a) b).trans v,
    (le_mul_of_one_le_left (zero_le_one.trans b) a).trans v,
    (le_mul_of_one_le_left (zero_le_one.trans c) ab).trans u,
    (le_mul_of_one_le_left (zero_le_one.trans d) abc).trans ht⟩

private theorem cySquareReal91 {t T : ℝ} (h : ht4 t ≤ T) : t^2 ≤ (4*T)^2 := by
  have v : |t|/4 ≤ T := (le_max_right _ _).trans h
  rw [←sq_abs t]
  exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2

private theorem cySquareImag91 {u v T : ℝ} (h : imHt4 u v ≤ T) :
    u^2 + v^2 ≤ (4*T)^2 := by
  have t : Real.sqrt ((u/4)^2+(v/4)^2) ≤ T := (le_max_right _ _).trans h
  have e := pow_le_pow_left₀ (Real.sqrt_nonneg _) t 2
  rw [Real.sq_sqrt (by positivity)] at e
  linarith only [e]

private theorem cyPairSquares91 {u v w z T : ℝ} {imag : Bool}
    (ht : (if imag then imHt4 u v * imHt4 w z * imHt4 u (-v) * imHt4 w (-z)
      else ht4 (u+v) * ht4 (w+z) * ht4 (u-v) * ht4 (w-z)) ≤ T) :
    1 ≤ T ∧ u^2+v^2 ≤ (4*T)^2 ∧ w^2+z^2 ≤ (4*T)^2 := by
  cases imag
  · simp only [Bool.false_eq_true,ite_false] at ht
    have on (t : ℝ) : 1 ≤ ht4 t := le_max_left _ _
    obtain ⟨h,a,b,c,d⟩ := cyFactorCaps91 (on _) (on _) (on _) (on _) ht
    exact ⟨h,by linarith only [cySquareReal91 a,cySquareReal91 c],
      by linarith only [cySquareReal91 b,cySquareReal91 d]⟩
  · simp only [ite_true] at ht
    have on (u v : ℝ) : 1 ≤ imHt4 u v := le_max_left _ _
    obtain ⟨h,a,b,_⟩ := cyFactorCaps91 (on _ _) (on _ _) (on _ _) (on _ _) ht
    exact ⟨h,cySquareImag91 a,cySquareImag91 b⟩

theorem cyBounded91 {R x y T : ℝ} {imag : Bool} {a b c d : ℤ}
    (hr : 1 ≤ R) (hxy : 2 ≤ x^2+y^2)
    (ht : (if imag then imMeasure4 R x y a b c d else measure4 R x y a b c d) ≤ T) :
    (a:ℝ)^2+(b:ℝ)^2+(c:ℝ)^2+(d:ℝ)^2 ≤ (4*T)^2 ∧ 1 ≤ T := by
  obtain ⟨h,u,v⟩ := cyPairSquares91 (imag := imag)
    (u := a+b*R) (v := c*x+d*y) (w := a-b*R) (z := c*y-d*x) ht
  have hr2 : 1 ≤ R^2 := by nlinarith only [hr]
  have b2 := mul_le_mul_of_nonneg_right hr2 (sq_nonneg (b:ℝ))
  have cd := mul_le_mul_of_nonneg_right hxy (show 0 ≤ (c:ℝ)^2+(d:ℝ)^2 by positivity)
  exact ⟨by linarith only [u,v,b2,cd],h⟩

variable {B q : ℕ} {imag : Bool} {S : Set ℝ}

theorem cyFiniteBelow91 (s : PPWChart91 B q imag S) (b : 1 ≤ B) (o : OKq B q)
    (T : ℝ) : (S ∩ Set.Iic T).Finite := by
  let R := cyR91 B
  let x := cyX91 B q
  let y := cyY91 B q
  obtain ⟨hr,_,_,xy,_⟩ := radical_data91 (R := R) (x := x) (y := y) b o rfl rfl rfl
  have qp : 1 ≤ (q:ℝ) := by exact_mod_cast (show 1 ≤ q from o.1)
  have hxy : 2 ≤ x^2+y^2 := by
    nlinarith only [xy,one_le_mul_of_one_le_of_one_le qp hr,sq_nonneg (x-y)]
  let I : Set ℤ := Set.Icc ⌈-(4*T)⌉ ⌊4*T⌋
  let f (v : CyVec91) :=
    if imag then imMeasure4 R x y v.1 v.2.1 v.2.2.1 v.2.2.2
    else measure4 R x y v.1 v.2.1 v.2.2.1 v.2.2.2
  have hi : I.Finite := Set.finite_Icc _ _
  apply ((hi.prod (hi.prod (hi.prod hi))).image f).subset
  rintro t ⟨hw,ht⟩
  obtain ⟨i,j,k,l,_,_,rfl⟩ := (cyHeightIff91 s t).mp hw
  obtain ⟨p,w⟩ := cyBounded91 (imag := imag) (T := T) (a := i) (b := j) (c := k) (d := l)
    hr hxy (Set.mem_Iic.mp ht)
  have mem (m : ℤ) (hm : (m:ℝ)^2 ≤ (4*T)^2) : m ∈ I :=
    ⟨Int.ceil_le.mpr (by nlinarith only [hm,w]),Int.le_floor.mpr (by nlinarith only [hm,w])⟩
  have a := sq_nonneg (i:ℝ)
  have c := sq_nonneg (j:ℝ)
  have d := sq_nonneg (k:ℝ)
  have e := sq_nonneg (l:ℝ)
  exact ⟨(i,j,k,l),⟨mem i (by linarith only [p,c,d,e]),mem j (by linarith only [p,a,d,e]),
    mem k (by linarith only [p,a,c,e]),mem l (by linarith only [p,a,c,d])⟩,rfl⟩

theorem cyChartMin91 (s : PPWChart91 B q imag S) (b : 1 ≤ B) (o : OKq B q) :
    IsLeast S (sInf S) := by
  obtain ⟨t,h⟩ : S.Nonempty := ⟨_,cyCandidate91 s 0 0⟩
  have fin := cyFiniteBelow91 s b o t
  have ne := fin.toFinset_nonempty.mpr ⟨t,h,Set.mem_Iic.mpr le_rfl⟩
  let m := fin.toFinset.min' ne
  have hm : m ∈ S ∩ Set.Iic t := fin.mem_toFinset.mp (min'_mem _ ne)
  have mn : IsLeast S m := by
    refine ⟨hm.1,?_⟩
    intro y hy
    rcases le_total y t with hyt|hty
    · exact min'_le _ y (fin.mem_toFinset.mpr ⟨hy,Set.mem_Iic.mpr hyt⟩)
    · exact (Set.mem_Iic.mp hm.2).trans hty
  rw [mn.csInf_eq]
  exact mn

theorem cyAttained91 {κ : Type*} {P : κ → Prop} {D : κ → ℝ} {H : κ → Set ℝ}
    (z : PPW91 P D H imag) (B q : ℕ) (b : 1 ≤ B) (ok : OKB B) (o : OKq B q) :
    IsLeast (H (z.field (B,q))) (sInf (H (z.field (B,q)))) :=
  cyChartMin91 (z.chart B q b ok.1 o) b o

#print axioms cyBounded91
#print axioms cyFiniteBelow91
#print axioms cyChartMin91
#print axioms cyAttained91
#check cyAttained91
end K91
