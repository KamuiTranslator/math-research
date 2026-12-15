import KSZ92
open Matrix Finset
open scoped ComplexConjugate
noncomputable section
namespace SC92

private def block {m : ℕ} (n a : ℕ) (h : a + n ≤ m) : Finset (Fin m) :=
  (univ : Finset (Fin n)).map
    ⟨fun i => ⟨a + i.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt a) h⟩,
     fun _ _ e => Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))⟩

private lemma block_card {m n a : ℕ} (h : a + n ≤ m) :
    (block n a h).card = n := by simp [block]

private lemma block_disjoint {m n a b : ℕ} {ha : a + n ≤ m} {hb : b + n ≤ m}
    (hab : a + n ≤ b) : Disjoint (block n a ha) (block n b hb) := by
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨u, _, rfl⟩ := mem_map.mp hi
  obtain ⟨v, _, eq⟩ := mem_map.mp hj
  have e : b + v.val = a + u.val := congrArg Fin.val eq
  omega

variable {A : Type} [Fintype A] [DecidableEq A]
  {I J K L : Finset A}

/-- Disjoint opposite blocks kill each diagonal summand in the partial trace. -/
private lemma mask_normal (X : Op A) (hil : Disjoint I L) (hjk : Disjoint J K) :
    normal (diff (mask X I J K L)) := by
  let Y := mask X I J K L
  have ext1 (i j k : A) : Y (i,j) (k,i) = 0 := by
    apply if_neg
    exact fun h => disjoint_left.mp hil h.1 h.2.2.2
  have ext2 (i j k : A) : Y (i,j) (j,k) = 0 := by
    apply if_neg
    exact fun h => disjoint_left.mp hjk h.2.1 h.2.2.1
  change normal (diff Y)
  refine ⟨?_, ?_, ?_⟩
  · apply Matrix.IsHermitian.ext
    intro i j
    simp only [diff, SC89.flipW, Matrix.of_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.conjTranspose_apply, star_sub, star_add, star_star]
    ring
  · ext i j
    simp only [diff, SC89.flipW, Matrix.of_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.neg_apply, Prod.swap_swap]
    ring
  · have right (i j : A × A) : (diff Y * F A) i j = diff Y i j.swap := by
      simp [Matrix.mul_apply, F, mul_ite]
    ext i j
    simp only [SC89.part, SC89.flipW, Matrix.of_apply, right, Prod.swap_prod_mk,
      Matrix.zero_apply]
    apply sum_eq_zero
    intro s _
    simp [diff, SC89.flipW, ext1, ext2]

private lemma mask_energy (X : Op A) (hx : ∀ i j, Complex.normSq (X i j) = 1)
    (hij : Disjoint I J) (hik : Disjoint I K) (hil : Disjoint I L) :
    ((I ×ˢ J).card : ℝ) * (K ×ˢ L).card ≤ hs2 (diff (mask X I J K L)) := by
  let D := diff (mask X I J K L)
  have keep (i : A × A) (hi : i ∈ I ×ˢ J) (j : A × A) (hj : j ∈ K ×ˢ L) :
      D i j = X i j := by
    obtain ⟨hi₁, hi₂⟩ := mem_product.mp hi
    obtain ⟨hj₁, hj₂⟩ := mem_product.mp hj
    have hj₁' : j.1 ∉ I := fun h => disjoint_left.mp hik h hj₁
    have hi₂' : i.2 ∉ I := fun h => disjoint_left.mp hij h hi₂
    have hj₂' : j.2 ∉ I := fun h => disjoint_left.mp hil h hj₂
    simp [D, diff, mask, SC89.flipW, hi₁, hi₂, hj₁, hj₂, hj₁', hi₂', hj₂']
  calc
    _ = ∑ _i ∈ I ×ˢ J, ∑ _j ∈ K ×ˢ L, (1 : ℝ) := by simp
    _ ≤ ∑ i ∈ I ×ˢ J, ∑ j, Complex.normSq (D i j) := by
      refine sum_le_sum fun i hi => ?_
      calc
        _ = ∑ j ∈ K ×ˢ L, Complex.normSq (D i j) := by
          exact sum_congr rfl fun j hj => by rw [keep i hi j hj, hx]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
          fun _ _ _ => Complex.normSq_nonneg _
    _ ≤ hs2 D := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun _ _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem mask_large {m : ℕ} (hm : 8 ≤ m) (X : Op (Fin m))
    (hx : ∀ i j, Complex.normSq (X i j) = 1) :
    ∃ I J K L : Finset (Fin m), normal (diff (mask X I J K L)) ∧
      (m:ℝ)^2 / 64 ≤ hs (diff (mask X I J K L)) := by
  let n := m / 4
  let I : Finset (Fin m) := block n 0 (by omega)
  let J : Finset (Fin m) := block n n (by omega)
  let K : Finset (Fin m) := block n (2*n) (by omega)
  let L : Finset (Fin m) := block n (3*n) (by omega)
  have hij : Disjoint I J := block_disjoint (by omega)
  have hik : Disjoint I K := block_disjoint (by omega)
  have hil : Disjoint I L := block_disjoint (by omega)
  have hjk : Disjoint J K := block_disjoint (by omega)
  refine ⟨I, J, K, L, mask_normal X hil hjk, ?_⟩
  have energy := mask_energy X hx hij hik hil
  simp only [card_product, I, J, K, L, block_card, Nat.cast_mul] at energy
  apply Real.le_sqrt_of_sq_le
  refine le_trans ?_ energy
  have hnat : m ≤ 8 * n := by omega
  have hreal : (m:ℝ) ≤ 8 * (n:ℝ) := by exact_mod_cast hnat
  have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hreal 2
  have lower : (m:ℝ)^2 / 64 ≤ (n:ℝ) * n := by linarith
  rw [← pow_two]
  exact pow_le_pow_left₀ (div_nonneg (sq_nonneg _) (by norm_num)) lower 2

#print axioms mask_large
end SC92
end
