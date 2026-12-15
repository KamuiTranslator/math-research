import Interface91

/-! S91 R1. The integral nonsquare obstruction used in §6 of Mahler R3. -/
namespace K91

/-- The valuation of a prime dividing the second radicand has opposite parity
    on the two sides. No choice of nontrivial signed integral coordinates gives equality. -/
theorem brNe {a b : ℕ} (ha : 0 < a) (hb : 1 < b) (hf : Box90.free b)
    (hc : Nat.Coprime a b) {x y : ℤ} (h : x ≠ 0 ∨ y ≠ 0) :
    (a:ℤ)*x^2 ≠ (b:ℤ)*y^2 := by
  intro he
  have hn := congrArg Int.natAbs he
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at hn
  have hp : 0 < a * x.natAbs^2 := by
    rcases h with hx | hy
    · exact Nat.mul_pos ha (pow_pos (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hx)) 2)
    · rw [hn]
      exact Nat.mul_pos (by omega) (pow_pos (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hy)) 2)
  have hx : x.natAbs^2 ≠ 0 := fun e => hp.ne' (by rw [e, mul_zero])
  have hy : y.natAbs^2 ≠ 0 := fun e => hp.ne' (by rw [hn, e, mul_zero])
  obtain ⟨p, pp, pd⟩ := Nat.exists_prime_and_dvd hb.ne'
  have pa : ¬ p ∣ a := by
    intro hpa
    have hpd := Nat.dvd_gcd hpa pd
    rw [hc.gcd_eq_one] at hpd
    exact pp.ne_one (Nat.eq_one_of_dvd_one hpd)
  have hbn : b ≠ 0 := by omega
  have h1 : 1 ≤ b.factorization p :=
    (pp.pow_dvd_iff_le_factorization hbn).mp (by simpa using pd)
  have h2 : ¬ 2 ≤ b.factorization p := by
    intro h2
    exact pp.ne_one (hf p ((pp.pow_dvd_iff_le_factorization hbn).mpr h2))
  have eq := congrArg (fun n : ℕ => n.factorization p) hn
  rw [Nat.factorization_mul ha.ne' hx, Nat.factorization_mul hbn hy,
    Nat.factorization_pow, Nat.factorization_pow, Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd pa, Finsupp.smul_apply, Finsupp.smul_apply,
    smul_eq_mul, smul_eq_mul] at eq
  omega

#print axioms brNe
end K91
