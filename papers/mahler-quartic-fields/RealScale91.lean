import Interface91
import ImagScale91Sum
import Move91

/-! S91 R1, paper R3 §4. The constant in the second real cyclic row
is uniform even when the exponent of Y is zero or T² and R³ balance. -/

noncomputable section
open Filter Finset
namespace K91
variable {κ : Type*} {P : κ → Prop} {D M : κ → ℝ}
set_option maxHeartbeats 1600000

private theorem realPowers {t W : ℝ} (ht : 1/3 ≤ t) (hw : 1 ≤ W) :
    let X := W^((6*t-1)/8)
    let Y := W^((1-2*t)/4)
    Y^3 ≤ X^2 ∧ X^4*Y^6 = W ∧ X^2*Y = W^t ∧ X^2 = W^((6*t-1)/4) := by
  have hp : 0 < W := by linarith
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_mul_natCast hp.le]
    apply Real.rpow_le_rpow_of_exponent_le hw
    norm_num
    linarith
  · rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp]
    convert Real.rpow_one W using 2
    ring
  · rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp]
    congr 1
    ring
  · rw [← Real.rpow_mul_natCast hp.le]
    congr 1
    ring

private theorem realRadius {B : ℕ} {Y : ℝ} (hy : 1 ≤ Y) (hb : 1 ≤ B)
    (lo : Y ≤ 2*(B:ℝ)) (hi : (B:ℝ) ≤ 2*Y) :
    let R := Real.sqrt ((B:ℝ)^2+1)
    1 ≤ R ∧ R^2 = ↑(B^2+1 : ℕ) ∧ Y ≤ 2*R ∧ R ≤ 3*Y := by
  have h : (1:ℝ) ≤ B := by exact_mod_cast hb
  have g : (B:ℝ) ≤ Real.sqrt ((B:ℝ)^2+1) :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr (by linarith)
  refine ⟨h.trans g, ?_, by linarith only [lo,g], ?_⟩
  · rw [Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  · exact Real.sqrt_le_iff.mpr ⟨by linarith, by
      nlinarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2,hy,sq_nonneg (Y-1)]⟩

private theorem realWindow {R : ℝ} {T q : ℕ} (rp : 1 ≤ R) (tp : 1 ≤ T)
    (win : InWindow R T q) : (T:ℝ)^2 ≤ q ∧ (q:ℝ) ≤ 9*(T:ℝ)^2 := by
  obtain ⟨b,lb,ub,lo,hi⟩ := win
  have x : (T:ℝ) ≤ b := by exact_mod_cast lb
  have y : (b:ℝ) ≤ 2*T := by exact_mod_cast ub
  have t : (1:ℝ) ≤ T := by exact_mod_cast tp
  have rl : 1 ≤ 2*R/(R+1) := (le_div_iff₀ (by linarith)).mpr (by linarith)
  have ru : 2*R/(R+1) ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have e : (T:ℝ)/(100*R) ≤ T := (div_le_iff₀ (by linarith)).mpr (by
    nlinarith only [t, mul_le_mul_of_nonneg_left rp (Nat.cast_nonneg T)])
  constructor
  · linarith only [lo,pow_le_pow_left₀ (Nat.cast_nonneg _) x 2,
      mul_le_mul_of_nonneg_right rl (sq_nonneg (b:ℝ))]
  · nlinarith only [hi,e,t,sq_nonneg ((T:ℝ)-1),pow_le_pow_left₀ (Nat.cast_nonneg _) y 2,
      mul_le_mul_of_nonneg_right ru (sq_nonneg (b:ℝ))]

private theorem realFit (h : CyBound P D M false) {B q T : ℕ} {t W X Y : ℝ}
    (xp : 1 ≤ X) (yp : 1 ≤ Y)
    (we : X^4 * Y^6 = W) (me : X^2 * Y = W^t)
    (hb : 1 ≤ B) (ok : OKB B) (hq : OKq B q)
    (tp : 1 ≤ T) (tl : X ≤ T) (tu : (T:ℝ) ≤ 2*10^7*X)
    (rp : 1 ≤ Real.sqrt ((B:ℝ)^2+1)) (rl : Y ≤ 2*Real.sqrt ((B:ℝ)^2+1))
    (ru : Real.sqrt ((B:ℝ)^2+1) ≤ 3*Y) (win : InWindow (Real.sqrt ((B:ℝ)^2+1)) T q) :
    Fit P D M (10^40) W t (h.field (B,q)) := by
  let R := Real.sqrt ((B:ℝ)^2+1)
  have re : R^2 = (B:ℝ)^2+1 := Real.sq_sqrt (by positivity)
  obtain ⟨dl,du⟩ := h.disc B q hb ok hq
  rw [← re, ← pow_mul, show (2:ℕ)*3=6 from rfl] at dl du
  obtain ⟨ml,mu⟩ := h.realH rfl B q T hb ok hq tp win
  obtain ⟨ql,qu⟩ := realWindow rp tp win
  have xl : X^2 ≤ q := (pow_le_pow_left₀ (by linarith) tl 2).trans ql
  have xu : (q:ℝ) ≤ 10^16*X^2 := by
    linarith only [qu,pow_le_pow_left₀ (Nat.cast_nonneg _) tu 2,sq_nonneg X]
  have yp' : 0 ≤ Y := by linarith
  have rp' : 0 ≤ R := by unfold R; positivity
  have q0 : 0 ≤ (q:ℝ) := Nat.cast_nonneg _
  have x0 : 0 ≤ X^2 := sq_nonneg X
  have a := mul_le_mul (pow_le_pow_left₀ x0 xl 2)
    (pow_le_pow_left₀ yp' rl 6) (by positivity) (by positivity)
  have b := mul_le_mul (pow_le_pow_left₀ q0 xu 2)
    (pow_le_pow_left₀ rp' ru 6) (by positivity) (by positivity)
  have c := mul_le_mul xl rl yp' q0
  have d := mul_le_mul xu ru rp' (by positivity)
  unfold R at dl du b
  have w0 : 0 ≤ W := by rw [← we]; positivity
  have m0 : 0 ≤ W^t := by rw [← me]; positivity
  refine ⟨h.kind B q hb ok hq, ?_, ?_, ?_, ?_⟩
  · linarith only [a,dl,we,w0]
  · linarith only [b,du,we,w0]
  · linarith only [c,ml,me,m0]
  · linarith only [d,mu,me,m0]

/-- R3 §4. The threshold may depend on t. The comparison constant does not. -/
theorem realScale (h : CyBound P D M false) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ t : ℝ, 1/3 ≤ t → t ≤ 1/2 →
      Scale P D M t ((6*t-1)/4) A := by
  refine ⟨10^40,by norm_num,?_⟩
  intro t l u
  obtain ⟨N,moving⟩ := Move91.moving
  have a : 0 < (6*t-1)/8 := by linarith
  have c : 0 ≤ (1-2*t)/4 := by linarith
  unfold Scale
  filter_upwards [eventually_ge_atTop (1:ℝ), scaleB91 c,
    (tendsto_rpow_atTop a).eventually (eventually_ge_atTop N)] with W hw bs large
  let X := W^((6*t-1)/8)
  let Y := W^((1-2*t)/4)
  let T := ⌈(10:ℝ)^7*X⌉₊
  have xp : 1 ≤ X := Real.one_le_rpow hw a.le
  have yp : 1 ≤ Y := Real.one_le_rpow hw c
  have yp' : 0 < Y := by linarith only [yp]
  have tl : 10^7*X ≤ T := Nat.le_ceil _
  have tu : (T:ℝ) ≤ 2*10^7*X := by
    have g : (T:ℝ) < 10^7*X+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [g,xp]
  have tx : X ≤ T := by linarith only [tl,xp]
  have tp : 1 ≤ T := by exact_mod_cast (xp.trans tx)
  have tn : N ≤ T := le_trans large tx
  obtain ⟨balance,we,me,ce⟩ := realPowers l hw
  change Y^3 ≤ X^2 at balance
  obtain ⟨S,card,good⟩ := bs
  have sel : ∀ b ∈ S, 1 ≤ b ∧ OKB b := fun b hb =>
    ⟨(good b hb).1, (good b hb).2.1⟩
  have e : W^((6*t-1)/4) ≤ Y*(X^2/Y) := by
    rw [← ce, mul_div_cancel₀ _ yp'.ne']
  refine cySigma91 (C:=300000) h card sel (by norm_num) (by positivity) e ?_
  intro b hb
  obtain ⟨bp,ok,bl,bu⟩ := good b hb
  obtain ⟨rp,re,rl,ru⟩ := realRadius yp bp bl bu
  let R := Real.sqrt ((b:ℝ)^2+1)
  change R ≤ 3*Y at ru
  have bal : (10^6:ℝ)^2 * R^3 ≤ (T:ℝ)^2 := by
    have r0 : 0 ≤ R := by unfold R; positivity
    linarith only [balance,pow_le_pow_left₀ r0 ru 3,
      pow_le_pow_left₀ (by positivity) tl 2,sq_nonneg X]
  obtain ⟨Q,sz,mem⟩ := moving (b^2+1) T R rp re ok.2 tn bal
  refine ⟨Q,?_,?_⟩
  · apply (div_le_iff₀ yp').mpr
    linarith only [sz, pow_le_pow_left₀ (by positivity) tx 2,
      mul_le_mul_of_nonneg_right ru (Nat.cast_nonneg Q.card)]
  · intro q hq
    obtain ⟨pos,odd,cop,free,win⟩ := mem q hq
    have oq : OKq b q := ⟨pos,odd,cop,free⟩
    exact ⟨oq,realFit h xp yp we me bp ok oq tp tx tu rp rl ru win⟩

#print axioms realScale
end K91
