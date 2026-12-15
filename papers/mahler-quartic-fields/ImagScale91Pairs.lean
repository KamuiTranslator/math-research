import GoodB91
import Interface91
import Qsmall91

/-! S91 R1. R3 §5. Uniform constants in the separate choices of B and q.
The threshold for W may depend on the fixed pair of exponents. -/
open Finset Filter
namespace K91
noncomputable section
set_option maxHeartbeats 1500000

theorem scaleB91 {u : ℝ} (hu : 0 ≤ u) : ∀ᶠ W : ℝ in atTop,
    ∃ S : Finset ℕ, W^u ≤ 96*(S.card:ℝ) ∧ ∀ b ∈ S,
      1 ≤ b ∧ OKB b ∧ W^u ≤ 2*(b:ℝ) ∧ (b:ℝ) ≤ 2*W^u := by
  obtain ⟨N,many⟩ := GoodB91.many
  have ev : ∀ᶠ W : ℝ in atTop, ⌊W^u⌋₊ = 1 ∨ N ≤ ⌊W^u⌋₊ := by
    rcases hu.eq_or_lt with e|h
    · rw [←e]
      simp
    · filter_upwards [(tendsto_rpow_atTop h).eventually (eventually_ge_atTop (N:ℝ))]
        with W hW using Or.inr (Nat.le_floor hW)
  filter_upwards [ev, eventually_ge_atTop (1:ℝ)] with W hw hW
  let Y := ⌊W^u⌋₊
  obtain ⟨S,card,mem⟩ := many Y hw
  have y1 : 1 ≤ Y := Nat.le_floor (by simpa using Real.one_le_rpow hW hu)
  have y1' : (1:ℝ) ≤ Y := by exact_mod_cast y1
  have yt : (Y:ℝ) ≤ W^u := Nat.floor_le (zero_le_one.trans (Real.one_le_rpow hW hu))
  have ty : W^u < (Y:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨S,?_,?_⟩
  · have c : (Y:ℝ) ≤ 48 * S.card := by exact_mod_cast card
    linarith
  · intro b hb
    obtain ⟨bl,bu,sq,good⟩ := mem b hb
    have l : (Y:ℝ) ≤ b := by exact_mod_cast bl
    have r : (b:ℝ) ≤ 2*Y := by exact_mod_cast bu
    exact ⟨y1.trans bl,⟨sq,good⟩,by linarith,by linarith⟩

theorem scaleQ91 {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : ∀ᶠ W : ℝ in atTop,
    ∀ b : ℕ, OKB b → (b:ℝ) ≤ 2*W^u →
      ∃ Q : Finset ℕ, W^v ≤ 100*(Q.card:ℝ) ∧ ∀ q ∈ Q,
        OKq b q ∧ W^v ≤ (q:ℝ) ∧ (q:ℝ) ≤ 2*W^v := by
  rcases hv.eq_or_lt with e|h
  · rw [←e]
    apply Eventually.of_forall
    intro W b _ _
    refine ⟨{1},by norm_num,?_⟩
    intro q hq
    obtain rfl := mem_singleton.mp hq
    exact ⟨⟨by decide,Qsmall91.endpoint _⟩, by norm_num, by norm_num⟩
  obtain ⟨k,hk⟩ := exists_nat_gt ((1+u*2)/v)
  obtain ⟨M,qmany⟩ := Qsmall91.imaginary k
  filter_upwards [(tendsto_rpow_atTop h).eventually (eventually_ge_atTop M),
    eventually_ge_atTop (5:ℝ)] with W hw hW
  intro b hb bu
  have w1 : 1 ≤ W := by linarith
  have w0 : 0 < W := by linarith
  have py := Real.one_le_rpow w1 hu
  have high : (((b^2+1:ℕ):ℝ)) ≤ (W^v)^k := by
    have exp : 1 + u * (↑(2:ℕ) : ℝ) ≤ v * k := by
      have := (div_lt_iff₀ h).mp hk
      norm_num
      linarith
    have cmp := Real.rpow_le_rpow_of_exponent_le w1 exp
    rw [Real.rpow_mul_natCast w0.le,Real.rpow_add w0,Real.rpow_one,
      Real.rpow_mul_natCast w0.le] at cmp
    apply le_trans _ cmp
    push_cast
    nlinarith only [pow_le_pow_left₀ (Nat.cast_nonneg b) bu 2,
      mul_le_mul_of_nonneg_right hW (sq_nonneg (W^u)), one_le_pow₀ py (n:=2)]
  obtain ⟨Q,card,mem⟩ := qmany (by positivity) hw high hb.2
  refine ⟨Q,card,?_⟩
  intro q hq
  obtain ⟨ql,qu,odd,cop,free⟩ := mem q hq
  have pos : 0 < q := by exact_mod_cast (Real.rpow_pos_of_pos w0 v).trans ql
  exact ⟨⟨pos,odd,cop,free⟩,ql.le,qu⟩

#print axioms scaleB91
#print axioms scaleQ91
end
end K91
