import Interface91
import BiGap91

/-! KAMUI-MAHLER-FULL-20261215-S91-R1, R3 §6.
  Write X = W^a. The expanded exponents b = aρ and c = a(1-ρ)/2
  avoid dividing by θ. In each rectangle ℓ and v have scales W^b and W^c,
  and ℓv² has scale W^(b+2c) = X. The constant is absolute for all four rows.
-/

open Filter
noncomputable section
namespace K91
variable {κ : Type*} {P : κ → Prop} {D M : κ → ℝ} {s : Shape}

set_option maxHeartbeats 800000

private theorem biRectangle {Y Z X l v : ℝ} (y : 1 ≤ Y) (z : 1 ≤ Z)
    (x : 1 ≤ X) (rel : Y*Z^2 = X)
    (ll : 3*Y ≤ l) (lu : l ≤ 2*(3*Y))
    (vl : 2*Z ≤ v) (vu : v ≤ 2*(2*Z)) :
    X ≤ l*v^2+1 ∧ l*v^2+1 ≤ 97*X := by
  have y0 : 0 ≤ Y := by linarith
  have z0 : 0 ≤ Z := by linarith
  have v0 : 0 ≤ v := by linarith
  have lo := mul_le_mul ll (pow_le_pow_left₀ (by positivity) vl 2)
    (by positivity) (by linarith)
  have hi := mul_le_mul lu (pow_le_pow_left₀ v0 vu 2)
    (by positivity) (by positivity)
  constructor <;> nlinarith only [lo,hi,rel,x]

private theorem biProduct (s : Shape) {X Y l m : ℝ}
    (x : 1 ≤ X) (y : 1 ≤ Y)
    (ll : 3*Y ≤ l) (lu : l ≤ 2*(3*Y))
    (ml : X ≤ m) (mu : m ≤ 97*X) :
    let U := if s = .low then Y*X*X else Y*X
    U ≤ multi s l m ∧ multi s l m ≤ 57624 * U := by
  have y0 : 0 ≤ Y := by linarith
  have x0 : 0 ≤ X := by linarith
  have m0 : 0 ≤ m := by linarith
  have lo : Y*X ≤ l*m :=
    mul_le_mul (by linarith) ml x0 (by linarith)
  have hi : l*m ≤ 582*(Y*X) := by
    nlinarith only [mul_le_mul lu mu m0 (by positivity)]
  dsimp only [multi]
  split
  · constructor
    · exact mul_le_mul lo (by linarith) x0 ((mul_nonneg y0 x0).trans lo)
    · have aux : m+1 ≤ 98*X := by linarith
      nlinarith only [mul_le_mul hi aux (by linarith) (by positivity),
        show 0 ≤ Y*X*X by positivity]
  · exact ⟨lo, by linarith only [hi,show 0 ≤ Y*X by positivity]⟩

private theorem biAmount (s : Shape) {X m : ℝ}
    (x : 1 ≤ X) (ml : X ≤ m) (mu : m ≤ 97*X) :
    let H := if s = .mixed then X^2 else X
    H ≤ amount s m ∧ amount s m ≤ 9409 * H := by
  have x0 : 0 ≤ X := by linarith
  have m0 : 0 ≤ m := by linarith
  dsimp only [amount]
  split
  · exact ⟨pow_le_pow_left₀ x0 ml 2, by nlinarith only [pow_le_pow_left₀ m0 mu 2]⟩
  · exact ⟨ml,by linarith⟩

private theorem biFit (h : BiBound P D M s) {X Y Z W t : ℝ} {l v : ℕ}
    (x : 1 ≤ X) (y : 1 ≤ Y) (z : 1 ≤ Z) (rel : Y*Z^2 = X)
    (hd : (if s = .low then Y*X*X else Y*X)^2 = W)
    (hm : (if s = .mixed then X^2 else X) = W^t)
    (ll : 3*Y ≤ l) (lu : (l:ℝ) ≤ 2*(3*Y))
    (vl : 2*Z ≤ v) (vu : (v:ℝ) ≤ 2*(2*Z)) (ho : BiOK l v) :
    Fit P D M 1000000000000 W t (h.field (l,v)) := by
  let U := if s = .low then Y*X*X else Y*X
  have U0 : 0 ≤ U := by
    have x0 : 0 ≤ X := by linarith
    have y0 : 0 ≤ Y := by linarith
    unfold U
    split <;> positivity
  obtain ⟨ml,mu⟩ := biRectangle y z x rel ll lu vl vu
  obtain ⟨ul,uu⟩ := biProduct s x y ll lu ml mu
  obtain ⟨hl,hu⟩ := biAmount s x ml mu
  obtain ⟨dl,du⟩ := h.disc l v ho
  obtain ⟨al,au⟩ := h.height l v ho
  have lower := pow_le_pow_left₀ U0 ul 2
  have upper := pow_le_pow_left₀ (U0.trans ul) uu 2
  have h0 : 0 ≤ (if s = .mixed then X^2 else X) := by
    split
    · exact sq_nonneg X
    · linarith
  change U^2 = W at hd
  change _ ≤ (57624*U)^2 at upper
  refine ⟨h.kind l v ho,?_,?_,?_,?_⟩
  · nlinarith only [hd,lower,dl,sq_nonneg U]
  · nlinarith only [hd,upper,du,sq_nonneg U]
  · linarith only [hm,h0,hl,al]
  · linarith only [hm,h0,hu,au]

/-- Either side can be constant at an endpoint. The product exponent is positive. -/
private theorem largeRectangle {b c : ℝ} (he : 0 < b+c) (N : ℕ) :
    ∀ᶠ W : ℝ in atTop, (N:ℝ) ≤ max (3*W^b) (2*W^c) := by
  by_cases hb : 0 < b
  · filter_upwards [(tendsto_rpow_atTop hb).eventually (eventually_ge_atTop (N:ℝ))]
      with W hW
    change (N:ℝ) ≤ W^b at hW
    exact le_max_of_le_left (by linarith [Nat.cast_nonneg (α := ℝ) N])
  · have hc : 0 < c := by linarith
    filter_upwards [(tendsto_rpow_atTop hc).eventually (eventually_ge_atTop (N:ℝ))]
      with W hW
    change (N:ℝ) ≤ W^c at hW
    exact le_max_of_le_right (by linarith [Nat.cast_nonneg (α := ℝ) N])

private theorem biScale (h : BiBound P D M s) {t e : ℝ} (a b c : ℝ)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 < b+c)
    (ha : b+(c+c) = a) (hcard : b+c = e)
    (hd : 2*(if s = .low then b+a+a else b+a) = 1)
    (hm : (if s = .mixed then a+a else a) = t) :
    Scale P D M t e 1000000000000 := by
  classical
  obtain ⟨N,sieve⟩ := Bi91.bi_real
  filter_upwards [eventually_ge_atTop (1:ℝ),largeRectangle he N] with W W1 NW
  have W0 : 0 < W := by linarith
  have x := Real.one_le_rpow W1 (show 0 ≤ a by linarith)
  have y := Real.one_le_rpow W1 hb
  have z := Real.one_le_rpow W1 hc
  have rel : W^b * (W^c)^2 = W^a := by
    rw [sq, ← Real.rpow_add W0, ← Real.rpow_add W0, ha]
  have disc : (if s = .low then W^b * W^a * W^a else W^b * W^a)^2 = W := by
    rw [← Real.rpow_add W0, ← Real.rpow_add W0]
    have hh : (if s = .low then W^(b+a+a) else W^(b+a)) =
        W^(if s = .low then b+a+a else b+a) := by split <;> rfl
    rw [hh, sq, ← Real.rpow_add W0, ← two_mul, hd, Real.rpow_one]
  have height : (if s = .mixed then (W^a)^2 else W^a) = W^t := by
    rw [sq, ← Real.rpow_add W0, ← hm]
    split <;> rfl
  have size : (3*W^b)*(2*W^c) = 6*W^e := by
    rw [← hcard, Real.rpow_add W0]
    ring
  obtain ⟨S,card,ok⟩ := sieve _ _ (by linarith only [y] : 3 ≤ 3*W^b)
    (by linarith only [z] : 2 ≤ 2*W^c) NW
  have inj : Set.InjOn h.field ↑S := by
    rintro ⟨l,v⟩ hp ⟨k,w⟩ hq eq
    exact h.inj l v k w (ok _ hp).2.2.2.2 (ok _ hq).2.2.2.2 eq
  refine ⟨S.image h.field,?_,?_⟩
  · rw [Finset.card_image_of_injOn inj]
    rw [size] at card
    linarith only [card,Nat.cast_nonneg (α := ℝ) S.card]
  · intro f hf
    obtain ⟨⟨l,v⟩,hp,rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨ll,lu,vl,vu,ho⟩ := ok _ hp
    exact biFit h x y z rel disc height ll lu vl vu ho

/-- The first totally real row, including both transition points. -/
theorem biLowScale (h : BiBound P D M .low) (t : ℝ) (lo : 1/6 ≤ t) (hi : t ≤ 1/4) :
    Scale P D M t ((1-2*t)/4) 1000000000000 := by
  apply biScale h t (1/2-2*t) ((3*t-1/2)/2) <;> norm_num <;> linarith

/-- The second totally real row. -/
theorem biHighScale (h : BiBound P D M .high) (t : ℝ) (lo : 1/4 ≤ t) (hi : t ≤ 1/2) :
    Scale P D M t (1/4) 1000000000000 := by
  apply biScale h t (1/2-t) (t-1/4) <;> norm_num <;> linarith

/-- The imaginary row with two negative radicands. -/
theorem biNegScale (h : BiBound P D M .neg) (t : ℝ) (lo : 1/4 ≤ t) (hi : t ≤ 1/2) :
    Scale P D M t (1/4) 1000000000000 := by
  apply biScale h t (1/2-t) (t-1/4) <;> norm_num <;> linarith

/-- The imaginary row with one negative radicand. -/
theorem biMixedScale (h : BiBound P D M .mixed) (t : ℝ) (lo : 1/2 ≤ t) (hi : t ≤ 1) :
    Scale P D M t (1/4) 1000000000000 := by
  apply biScale h (t/2) ((1-t)/2) (t/2-1/4) <;> norm_num <;> linarith

#print axioms biLowScale
#print axioms biHighScale
#print axioms biNegScale
#print axioms biMixedScale
end K91
