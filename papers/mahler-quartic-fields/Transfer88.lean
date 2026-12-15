import Moving88

namespace Moving88
set_option maxHeartbeats 2500000
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem pack {T t L H r : F} (T0 : 0<T) (t0 : 0<t) (t2 : t^2=r)
    (l : 1≤L) (hp : 0<H)
    (p b : ℕ → ℕ) (n : ℕ)
    (den : ∀ i, i≤n → T≤(b i:F) ∧ (b i:F)≤2*T)
    (num : ∀ i, i≤n → 0<(p i:F))
    (low : ∀ i, i≤n → L*(b i:F)^2 < r*(p i:F)^2)
    (high : ∀ i, i≤n → r*(p i:F)^2 ≤ L*(b i:F)^2+H)
    (inc : ∀ i, i<n → p i*b (i+1)<p (i+1)*b i) :
    (n:F)*t < 4*H := by
  have e := steps T0 p b n
    (fun i hi => ⟨lt_of_lt_of_le T0 (den i hi).1,(den i hi).2⟩) inc
  by_cases i : n=0
  · subst n; simp [hp]
  obtain ⟨d1,d2⟩ := den 0 (Nat.zero_le n)
  obtain ⟨d3,d4⟩ := den n (le_refl _)
  have b0 := lt_of_lt_of_le T0 d1
  have c0 := lt_of_lt_of_le T0 d3
  have dn : 0<(n:F) := by exact_mod_cast Nat.pos_of_ne_zero i
  have o : (p 0:F)*b n < (p n:F)*b 0 := by
    apply (div_lt_div_iff₀ b0 c0).mp
    apply sub_pos.mp
    exact pos_of_mul_pos_right (lt_of_lt_of_le dn e) (by positivity)
  have delta := detBound b0 c0 (num 0 (by omega)) (num n (by omega)) t0 t2 l
    (low 0 (by omega)) (low n (by omega)) (high n (by omega)) (by linarith only [d2,d3]) o
  rw [div_sub_div _ _ c0.ne' b0.ne', ←mul_div_assoc, le_div_iff₀ (by positivity)] at e
  have m : T^2 ≤ (b n:F)*b 0 := by
    rw [sq]; exact mul_le_mul d3 d1 T0.le c0.le
  have g := le_trans (mul_le_mul_of_nonneg_left m dn.le) e
  apply lt_of_mul_lt_mul_right _ (sq_nonneg T)
  nlinarith only [mul_le_mul_of_nonneg_right g t0.le,
                  mul_lt_mul_of_pos_right delta (sq_pos_of_pos T0)]

theorem normProduct {x y c d q R B : F}
    (h : x*y=q*R) (g : x^2-y^2=2*q*B*R) :
    (c*x+d*y)*(c*y-d*x) = q*R*(c^2-d^2-2*B*c*d) := by
  linear_combination (c^2-d^2)*h-c*d*g

theorem budget {T R H K : F} (rp : 0<R)
    (hw : H*100*R=T) (balance : K^2*R^3 ≤ T^2) :
    K^2*R^2 ≤ 100*T*H := by
  apply le_of_mul_le_mul_left _ rp
  calc
    R*(K^2*R^2) = K^2*R^3 := by ring
    _ ≤ T^2 := balance
    _ = R*(100*T*H) := by linear_combination -T*hw

#print axioms pack
#print axioms normProduct
#print axioms budget
end Moving88
