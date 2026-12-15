import Three88

namespace Moving88
set_option maxHeartbeats 2300000
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem reduced {p b q c : ℕ} (hp : p.Coprime b) (hq : q.Coprime c)
    (bp : 0<b) (eq : p*c=q*b) : p=q ∧ b=c := by
  have bc := hp.symm.dvd_of_dvd_mul_right (m:=c) (by rw [Nat.mul_comm,eq]; exact dvd_mul_left _ _)
  have cb := hq.symm.dvd_of_dvd_mul_right (m:=b) (by rw [Nat.mul_comm,←eq]; exact dvd_mul_left _ _)
  have a := Nat.dvd_antisymm bc cb
  subst c
  exact ⟨Nat.eq_of_mul_eq_mul_right bp eq,rfl⟩

theorem detBound {b c p q r t L H : F} (b0 : 0<b) (c0 : 0<c)
    (p0 : 0<p) (q0 : 0<q) (t0 : 0<t) (t2 : t^2=r) (l : 1≤L)
    (bl : L*b^2 < r*p^2) (cl : L*c^2 < r*q^2)
    (ch : r*q^2 ≤ L*c^2+H) (cb : b≤2*c)
    (ord : p*c < q*b) :
    t*(q*b-p*c)<H := by
  have px : b<t*p := by
    have x : b^2 < (t*p)^2 := by
      rw [mul_pow,t2]; nlinarith only [bl,mul_le_mul_of_nonneg_right l (sq_nonneg b)]
    nlinarith only [x,b0,mul_pos t0 p0]
  have qx : c<t*q := by
    have x : c^2 < (t*q)^2 := by
      rw [mul_pow,t2]; nlinarith only [cl,mul_le_mul_of_nonneg_right l (sq_nonneg c)]
    nlinarith only [x,c0,mul_pos t0 q0]
  have sum : b^2 ≤ t*(q*b+p*c) := by
    nlinarith only [mul_le_mul_of_nonneg_left cb b0.le,
      mul_lt_mul_of_pos_left qx b0,mul_lt_mul_of_pos_left px c0]
  have lo := mul_le_mul_of_nonneg_left sum (mul_pos t0 (sub_pos.mpr ord)).le
  have hi : t*(q*b-p*c)*(t*(q*b+p*c)) < H*b^2 := by
    rw [show t*(q*b-p*c)*(t*(q*b+p*c))=t^2*(q^2*b^2-p^2*c^2) by ring,t2]
    nlinarith only [mul_le_mul_of_nonneg_right ch (sq_nonneg b),
                    mul_lt_mul_of_pos_right bl (sq_pos_of_pos c0)]
  exact lt_of_mul_lt_mul_right (lt_of_le_of_lt lo hi) (sq_nonneg b)

theorem steps {T : F} (t : 0<T) (p b : ℕ → ℕ) (n : ℕ)
    (den : ∀ i, i≤n → 0 < (b i:F) ∧ (b i:F)≤2*T)
    (inc : ∀ i, i<n → p i*b (i+1)<p (i+1)*b i) :
    (n:F) ≤ 4*T^2*((p n:F)/(b n:F)-(p 0:F)/(b 0:F)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih (fun i hi => den i (by omega)) (fun i hi => inc i (by omega))
    have e : p n*b (n+1)+1 ≤ p (n+1)*b n := inc n (by omega)
    have e' : (p n:F)*b (n+1)+1 ≤ (p (n+1):F)*b n := by exact_mod_cast e
    obtain ⟨u,u'⟩ := den n (by omega)
    obtain ⟨v,v'⟩ := den (n+1) (by omega)
    have a : (1:F)/(4*T^2) ≤ (p (n+1):F)/b (n+1) - (p n:F)/b n := by
      rw [div_sub_div _ _ v.ne' u.ne', div_le_div_iff₀ (by positivity) (by positivity)]
      have bet := mul_le_mul v' u' u.le (by positivity)
      nlinarith only [bet, mul_le_mul_of_nonneg_right e' (sq_nonneg T)]
    rw [div_le_iff₀ (by positivity)] at a
    rw [Nat.cast_succ]
    linarith only [prev,a]

#print axioms reduced
#print axioms detBound
#print axioms steps
end Moving88
