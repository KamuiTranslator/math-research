import PPW90
open Cyclic88 Finset
noncomputable section
namespace Box90
set_option maxHeartbeats 3600000

theorem bounded {R p s H : ℝ} {a b c d : ℤ}
    (h : 1≤R^2) (h1 : p^2+s^2=2*R^2)
    (small : measure4 R p s (a:ℝ) b c d ≤ H) :
    (a:ℝ)^2+(b:ℝ)^2+(c:ℝ)^2+(d:ℝ)^2 ≤ (4*H)^2 ∧ 1≤H := by
  let A := (a:ℝ)+b*R+(c*p+d*s)
  let B := (a:ℝ)-b*R+(c*s-d*p)
  let C := (a:ℝ)+b*R-(c*p+d*s)
  let D := (a:ℝ)-b*R-(c*s-d*p)
  have e : A^2+B^2+C^2+D^2=4*((a:ℝ)^2+R^2*((b:ℝ)^2+(c:ℝ)^2+(d:ℝ)^2)) := by
    unfold A B C D
    linear_combination 2*((c:ℝ)^2+(d:ℝ)^2)*h1
  change ht4 A*ht4 B*ht4 C*ht4 D ≤ H at small
  have on (x : ℝ) : 1 ≤ ht4 x := le_max_left _ _
  have a1 := one_le_mul_of_one_le_of_one_le (on A) (on B)
  have a2 := one_le_mul_of_one_le_of_one_le a1 (on C)
  have h2 := (le_mul_of_one_le_right (by linarith : 0≤ht4 A*ht4 B*ht4 C) (on D)).trans small
  have h3 := (le_mul_of_one_le_right (by linarith : 0≤ht4 A*ht4 B) (on C)).trans h2
  have sq (x : ℝ) (hx : ht4 x≤H) : x^2≤(4*H)^2 := by
    have l : |x|/4 ≤ H := (le_max_right _ _).trans hx
    rw [←sq_abs x]
    exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
  have pA := sq A ((le_mul_of_one_le_right (by linarith [on A]) (on B)).trans h3)
  have pB := sq B ((le_mul_of_one_le_left (by linarith [on B]) (on A)).trans h3)
  have pC := sq C ((le_mul_of_one_le_left (by linarith [on C]) a1).trans h2)
  have pD := sq D ((le_mul_of_one_le_left (by linarith [on D]) a2).trans small)
  have l := le_mul_of_one_le_left (by positivity : 0≤(b:ℝ)^2+(c:ℝ)^2+(d:ℝ)^2) h
  exact ⟨by linarith only [e,pA,pB,pC,pD,l],a1.trans h3⟩

theorem finite_below {κ : Type*} {m : Model κ} (z : LatticeData m)
    {x : ℕ × ℕ} (e : admiss x) (H : ℝ) :
    (m.heights (m.fieldOf x) ∩ Set.Iic H).Finite := by
  obtain ⟨R,p,s,r⟩ := real_roots e
  have h : 1≤R^2 := by
    rw [r.2.1]
    exact_mod_cast (show 1≤rad x from by
      have h := e.1
      unfold rad
      nlinarith)
  have h1 : p^2+s^2=2*R^2 := by linarith only [r.2.2.2.2.1,r.2.2.2.2.2]
  let I : Set ℤ := Set.Icc ⌈-(4*H)⌉ ⌊4*H⌋
  let f (v : Vec) := measure4 R p s (v.1:ℝ) v.2.1 v.2.2.1 v.2.2.2
  have hh : I.Finite := Set.finite_Icc _ _
  apply ((hh.prod (hh.prod (hh.prod hh))).image f).subset
  rintro t ⟨hw,ht⟩
  obtain ⟨a,b,c,d,_,rfl⟩ := z.scaled x e R p s r _ hw
  obtain ⟨q,w⟩ := bounded h h1 (a:=a) (b:=b) (c:=c) (d:=d) ht
  have mem (i : ℤ) (hi : (i:ℝ)^2≤(4*H)^2) : i∈I := by
    exact ⟨Int.ceil_le.mpr (by nlinarith),Int.le_floor.mpr (by nlinarith)⟩
  have v1 := sq_nonneg (a:ℝ)
  have v2 := sq_nonneg (b:ℝ)
  have v3 := sq_nonneg (c:ℝ)
  have v4 := sq_nonneg (d:ℝ)
  exact ⟨(a,b,c,d),⟨mem a (by linarith),mem b (by linarith),mem c (by linarith),
    mem d (by linarith)⟩,rfl⟩

theorem minimum {κ : Type*} {m : Model κ} (z : LatticeData m)
    {x : ℕ × ℕ} (e : admiss x) :
    IsLeast (m.heights (m.fieldOf x)) (sInf (m.heights (m.fieldOf x))) := by
  obtain ⟨R,p,s,v⟩ := real_roots e
  obtain ⟨H,h⟩ : (m.heights (m.fieldOf x)).Nonempty := ⟨_,z.integral x e R p s v 0⟩
  have hfin := finite_below z e H
  have hn := hfin.toFinset_nonempty.mpr ⟨H,h,Set.mem_Iic.mpr le_rfl⟩
  let t := hfin.toFinset.min' hn
  have hmem : t ∈ m.heights (m.fieldOf x) ∩ Set.Iic H := hfin.mem_toFinset.mp (min'_mem _ hn)
  have mn : IsLeast (m.heights (m.fieldOf x)) t := by
    refine ⟨hmem.1,?_⟩
    intro u hu
    rcases le_total u H with l|l
    · exact min'_le _ u (hfin.mem_toFinset.mpr ⟨hu,Set.mem_Iic.mpr l⟩)
    · exact (show t≤H from hmem.2).trans l
  rw [mn.csInf_eq]
  exact mn
variable {κ : Type*} {m : Model κ}

theorem firstRowMin (b : PPWInput m) :
    ∃ Z₀ : ℝ, 0<Z₀ ∧ ∀ t : ℝ, 1/6≤t → t≤1/3 → ∀ Z : ℝ, Z₀≤Z →
      ∃ T : Finset κ, Z^(1/12+t/2) ≤ (constant*32*1152)*T.card ∧
      ∀ i∈T, target m Z t i ∧ IsLeast (m.heights i) (sInf (m.heights i)) := by
  let m' := {m with typeOK := fun i => m.typeOK i ∧ IsLeast (m.heights i) (sInf (m.heights i))}
  have z := fromPPW b
  have z' : LatticeData m' := ⟨fun x hx => ⟨z.kind x hx,minimum z hx⟩,
    z.same,z.index,z.scaled,z.integral⟩
  obtain ⟨Z₀,h0,h⟩ := firstRow z'
  refine ⟨Z₀,h0,?_⟩
  intro t ht ht' Z hz
  obtain ⟨T,hT,c⟩ := h t ht ht' Z hz
  exact ⟨T,hT,fun i hi => ⟨⟨(c i hi).1.1,(c i hi).2⟩,(c i hi).1.2⟩⟩
#print axioms firstRowMin
#check firstRowMin
#print axioms bounded
#print axioms finite_below
#print axioms minimum
end Box90
