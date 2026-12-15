import Move91
open Finset
namespace MoveReal91
set_option maxHeartbeats 2500000

-- The cost of removing the interval with b = floor(T).
theorem short (S : Finset ℕ) {X H : ℝ} (hp : 0 ≤ H)
    (ok : ∀ q ∈ S, X < (q:ℝ) ∧ (q:ℝ) ≤ X+H) :
    (S.card:ℝ) ≤ 1+H := by
  by_cases ne : S.Nonempty
  · have gap : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (x:ℝ) ≤ (y:ℝ) → 1 ≤ (y:ℝ)-x := by
      intro x _ y _ h le
      have lt : x < y := lt_of_le_of_ne (by exact_mod_cast le) h
      have g : (x:ℝ)+1 ≤ (y:ℝ) := by exact_mod_cast lt
      linarith only [g]
    obtain ⟨x,hx,y,hy,c⟩ := Move91.packing S (fun q => (q:ℝ)) gap ne
    linarith only [c,(ok x hx).1,(ok y hy).2]
  · rw [not_nonempty_iff_eq_empty.mp ne,card_empty,Nat.cast_zero]
    linarith only [hp]

-- Taking n = floor(T) and discarding b = n leaves only n < b ≤ 2n,
-- hence T ≤ b ≤ 2T. Increasing the interval length preserves membership.
theorem moving : ∃ M : ℝ, ∀ (D : ℕ) (T R : ℝ),
    1 ≤ R → R^2 = D →
    (∑ p ∈ D.primeFactors.filter (fun p : ℕ => 3 ≤ p), 1/(p:ℝ)) ≤ 1/2 →
    M ≤ T → (2*10^6 : ℝ)^2 * R^3 ≤ T^2 →
    ∃ S : Finset ℕ, T^2 ≤ 10^6 * R * (S.card:ℝ) ∧ ∀ q ∈ S,
      0 < q ∧ Odd q ∧ Nat.Coprime q D ∧ Box90.free q ∧
      ∃ b : ℕ, T ≤ (b:ℝ) ∧ (b:ℝ) ≤ 2*T ∧ 2*R/(R+1)*(b:ℝ)^2 < (q:ℝ) ∧
      (q:ℝ) ≤ 2*R/(R+1)*(b:ℝ)^2 + T/(100*R) := by
  obtain ⟨m,ints⟩ := Move91.moving
  refine ⟨max (2*m) (10^6), ?_⟩
  intro D T R rl rd good big bal
  let n := ⌊T⌋₊
  have tm := (le_max_left _ _).trans big
  have tb := (le_max_right _ _).trans big
  have tp : 0 < T := by linarith only [tb]
  have rp : 0 < R := by linarith only [rl]
  have un : (n:ℝ) ≤ T := Nat.floor_le tp.le
  have ln : T < (n:ℝ) + 1 := Nat.lt_floor_add_one _
  have nl : 500000 ≤ (n:ℝ) := by linarith only [tb,ln]
  have np : 0 < (n:ℝ) := by linarith only [nl]
  have tn : T ≤ 2*(n:ℝ) := by linarith only [nl,ln]
  have ts := pow_le_pow_left₀ tp.le tn 2
  have bn : (10^6:ℝ)^2 * R^3 ≤ (n:ℝ)^2 := by nlinarith only [ts,bal]
  obtain ⟨S,c,ok⟩ := ints D n R rl rd good (by linarith only [tm,tn]) bn
  let L := 2*R/(R+1)
  let H := (n:ℝ)/(100*R)
  let X := L*(n:ℝ)^2
  let B := S.filter (fun q : ℕ => (q:ℝ) ≤ X+H)
  let G := S.filter (fun q : ℕ => ¬ (q:ℝ) ≤ X+H)
  have hp : 0 < H := by unfold H; positivity
  have hw : H*100*R = (n:ℝ) := by unfold H; field_simp
  have hl : 1 ≤ H := by
    have cub := (Move91.scales np rl hp hw bn).2.1
    by_contra! lt
    have sm := pow_lt_pow_left₀ lt hp.le (by decide : 3 ≠ 0)
    linarith only [cub,nl,sm]
  have bc : (B.card:ℝ) ≤ 1+H := by
    apply short B (X:=X) hp.le
    intro q hq
    obtain ⟨mem,hi⟩ := mem_filter.mp hq
    obtain ⟨_,_,_,_,b,lo,_,low,_⟩ := ok q mem
    have z : (n:ℝ)^2 ≤ (b:ℝ)^2 := pow_le_pow_left₀ np.le (by exact_mod_cast lo) 2
    exact ⟨(mul_le_mul_of_nonneg_left z (by unfold L; positivity : 0 ≤ L)).trans_lt low,hi⟩
  refine ⟨G,?_,?_⟩
  · have eq : (B.card:ℝ) + G.card = S.card := by
      exact_mod_cast (show B.card + G.card = S.card from card_filter_add_card_filter_not _)
    have cost : R*(B.card:ℝ) ≤ (n:ℝ)/50 := by
      linarith only [hw,mul_le_mul_of_nonneg_left (show (B.card:ℝ) ≤ 2*H by linarith only [bc,hl]) rp.le]
    rw [←eq] at c
    nlinarith only [cost,c,ts,mul_le_mul_of_nonneg_left nl np.le]
  · intro q hq
    obtain ⟨mem,avoid⟩ := mem_filter.mp hq
    obtain ⟨p,odd,cop,free,b,lo,hi,low,up⟩ := ok q mem
    have ne : n ≠ b := by
      intro e
      subst b
      exact avoid up
    have l : (n:ℝ)+1 ≤ (b:ℝ) := by exact_mod_cast (show n+1 ≤ b from lt_of_le_of_ne lo ne)
    have u : (b:ℝ) ≤ 2*n := by exact_mod_cast hi
    exact ⟨p,odd,cop,free,b,ln.le.trans l,by linarith only [u,un],low,
      up.trans (add_le_add_right (div_le_div_of_nonneg_right un (by positivity)) _)⟩

-- R3 Lemma 7 at real scale, with an explicit K₀ and a cardinal bound in units of TH.
theorem lemma7 : ∃ M : ℝ, ∀ (D : ℕ) (T R : ℝ),
    1 ≤ R → R^2 = D →
    (∑ p ∈ D.primeFactors.filter (fun p : ℕ => 3 ≤ p), 1/(p:ℝ)) ≤ 1/2 →
    M ≤ T → 2*10^6 * R^(3/2:ℝ) ≤ T →
    ∃ S : Finset ℕ, T*(T/(100*R)) ≤ 10000 * (S.card:ℝ) ∧ ∀ q ∈ S,
      0 < q ∧ Odd q ∧ Nat.Coprime q D ∧ Box90.free q ∧
      ∃ b : ℕ, T ≤ (b:ℝ) ∧ (b:ℝ) ≤ 2*T ∧ 2*R/(R+1)*(b:ℝ)^2 < (q:ℝ) ∧
      (q:ℝ) ≤ 2*R/(R+1)*(b:ℝ)^2 + T/(100*R) := by
  obtain ⟨M,go⟩ := moving
  refine ⟨M,?_⟩
  intro D T R rl rd good big bal
  have rp : 0 < R := by linarith only [rl]
  have bn := pow_le_pow_left₀ (by positivity) bal 2
  rw [mul_pow,←Real.rpow_mul_natCast rp.le,show (3/2:ℝ)*(↑(2:ℕ)) = ↑(3:ℕ) by norm_num,
     Real.rpow_natCast] at bn
  obtain ⟨S,c,ok⟩ := go D T R rl rd good big bn
  refine ⟨S,?_,ok⟩
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith only [c]

#print axioms short
#print axioms moving
#print axioms lemma7
end MoveReal91
