import KT84Check_K76

/- KT03 R24 K100. An arc against a spherical triangle o b c. The number of
   sides crossed has the parity of the ends inside. Three cases: both ends
   off the three circles, one end on the circle of b c, one end at c.
   The signs are checked by a finite table, the determinants by identities.
   Vectors only: no polygon, no diagram. -/
namespace KT84.Arc
open KT84.Actual (V3 smul plus det mix line det_back det_last det_twice det_scale det_scale')
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1000

/-! ## Statements -/

/-- The open arcs a a' and b b' cross. -/
def CutArc (a a' b b' : V3) : Prop :=
  (det a a' b < 0 ∧ 0 < det a a' b' ∧ 0 < det b b' a ∧ det b b' a' < 0) ∨
  (0 < det a a' b ∧ det a a' b' < 0 ∧ det b b' a < 0 ∧ 0 < det b b' a')

instance (a a' b b' : V3) : Decidable (CutArc a a' b b') := by
  unfold CutArc
  infer_instance

def Alike (x y : Int) : Prop := (0 < x ∧ 0 < y) ∨ (x < 0 ∧ y < 0)

instance (x y : Int) : Decidable (Alike x y) := by
  unfold Alike
  infer_instance

/-- x is inside the triangle o b c. -/
def Within (o b c x : V3) : Prop :=
  Alike (det x b c) (det o b c) ∧ Alike (det o x c) (det o b c) ∧
    Alike (det o b x) (det o b c)

instance (o b c x : V3) : Decidable (Within o b c x) := by
  unfold Within
  infer_instance

def bit (p : Prop) [Decidable p] : Nat := if p then 1 else 0

/-- y is on none of the three great circles of the triangle. -/
def Off (o b c y : V3) : Prop := det y b c ≠ 0 ∧ det o y c ≠ 0 ∧ det o b y ≠ 0

/-- p is not on the closed arc x y. -/
def Clear (x y p : V3) : Prop :=
  ∀ m s t : Nat, 0 < m → 0 < s+t → smul (m : Int) p ≠ mix s t x y

/-- Both ends are off the circles. The circle through x and y may contain
    b or c, but the closed arc may not. -/
def ArcOpen : Prop :=
  ∀ o b c x y : V3, det o b c ≠ 0 → Off o b c x → Off o b c y →
    det x y o ≠ 0 → Clear x y b → Clear x y c →
    (bit (CutArc x y o b) + bit (CutArc x y b c) + bit (CutArc x y c o) +
      bit (Within o b c x) + bit (Within o b c y)) % 2 = 0

/-- One end is s b + t c, neither b nor c. The points opposite to b and c
    are allowed. The arc enters if that end is on the side itself and y is
    on the side of o. -/
def ArcSide : Prop :=
  ∀ (o b c y : V3) (s t : Int), det o b c ≠ 0 → Off o b c y →
    ((s ≠ 0 ∧ t ≠ 0) ∨ (s = 0 ∧ t < 0) ∨ (t = 0 ∧ s < 0)) →
    det (plus (smul s b) (smul t c)) y o ≠ 0 →
    (bit (CutArc (plus (smul s b) (smul t c)) y o b) +
      bit (CutArc (plus (smul s b) (smul t c)) y c o) + bit (Within o b c y) +
      bit ((0 < s ∧ 0 < t) ∧ Alike (det y b c) (det o b c))) % 2 = 0

/-- One end is the corner c. The arc enters if it starts between the sides
    c b and c o. -/
def ArcCorner : Prop :=
  ∀ o b c y : V3, det o b c ≠ 0 → Off o b c y →
    (bit (CutArc c y o b) + bit (Within o b c y) +
      bit (Alike (det y b c) (det o b c) ∧ Alike (det o y c) (det o b c))) % 2 = 0

/-! ## Signs -/

/-- 0, 1, 2 for negative, zero, positive. -/
def sig (n : Int) : Fin 3 := if n < 0 then 0 else if n = 0 then 1 else 2

theorem sig_low {n : Int} (h : n < 0) : sig n = 0 := by
  unfold sig
  rw [ite_eq_left h]

theorem sig_mid {n : Int} (h : n = 0) : sig n = 1 := by
  unfold sig
  have k : ¬n < 0 := by omega
  rw [ite_eq_right k,ite_eq_left h]

theorem sig_top {n : Int} (h : 0 < n) : sig n = 2 := by
  unfold sig
  have k : ¬n < 0 := by omega
  have l : ¬n = 0 := by omega
  rw [ite_eq_right k,ite_eq_right l]

theorem sig_cases (n : Int) : (n < 0 ∧ sig n = 0) ∨ (n = 0 ∧ sig n = 1) ∨
    (0 < n ∧ sig n = 2) := by
  rcases Int.lt_trichotomy n 0 with k | k | k
  · exact Or.inl ⟨k,sig_low k⟩
  · exact Or.inr (Or.inl ⟨k,sig_mid k⟩)
  · exact Or.inr (Or.inr ⟨k,sig_top k⟩)

theorem is_low (n : Int) : sig n = 0 ↔ n < 0 := by
  constructor
  · intro h
    rcases Int.lt_trichotomy n 0 with k | k | k
    · exact k
    · rw [sig_mid k] at h
      exact absurd h (by decide)
    · rw [sig_top k] at h
      exact absurd h (by decide)
  · exact sig_low

theorem is_mid (n : Int) : sig n = 1 ↔ n = 0 := by
  constructor
  · intro h
    rcases Int.lt_trichotomy n 0 with k | k | k
    · rw [sig_low k] at h
      exact absurd h (by decide)
    · exact k
    · rw [sig_top k] at h
      exact absurd h (by decide)
  · exact sig_mid

theorem is_top (n : Int) : sig n = 2 ↔ 0 < n := by
  constructor
  · intro h
    rcases Int.lt_trichotomy n 0 with k | k | k
    · rw [sig_low k] at h
      exact absurd h (by decide)
    · rw [sig_mid k] at h
      exact absurd h (by decide)
    · exact k
  · exact sig_top

def mul3 (a b : Fin 3) : Fin 3 := if a = 1 ∨ b = 1 then 1 else if a = b then 2 else 0
def neg3 (a : Fin 3) : Fin 3 := if a = 0 then 2 else if a = 2 then 0 else 1
def zero3 (a b c : Fin 3) : Bool := (a == 2 || b == 2 || c == 2) == (a == 0 || b == 0 || c == 0)
def cut3 (p q r s : Fin 3) : Bool :=
  (p == 0 && q == 2 && r == 2 && s == 0) || (p == 2 && q == 0 && r == 0 && s == 2)
def in3 (a b c d : Fin 3) : Bool := a == d && b == d && c == d
def num (b : Bool) : Nat := if b = true then 1 else 0

theorem sig_mul (a b : Int) : sig (a*b) = mul3 (sig a) (sig b) := by
  rcases Int.lt_trichotomy a 0 with h | h | h
  · rcases Int.lt_trichotomy b 0 with k | k | k
    · rw [sig_low h,sig_low k,sig_top (Int.mul_pos_of_neg_of_neg h k)] <;> decide
    · rw [k,Int.mul_zero,sig_low h,sig_mid rfl] <;> decide
    · rw [sig_low h,sig_top k,sig_low (Int.mul_neg_of_neg_of_pos h k)] <;> decide
  · rw [h,Int.zero_mul,sig_mid rfl]
    generalize sig b = u
    revert u
    decide
  · rcases Int.lt_trichotomy b 0 with k | k | k
    · rw [sig_top h,sig_low k,sig_low (Int.mul_neg_of_pos_of_neg h k)] <;> decide
    · rw [k,Int.mul_zero,sig_top h,sig_mid rfl] <;> decide
    · rw [sig_top h,sig_top k,sig_top (Int.mul_pos h k)] <;> decide

theorem sig_neg (a : Int) : sig (-a) = neg3 (sig a) := by
  rcases Int.lt_trichotomy a 0 with h | h | h
  · rw [sig_low h,sig_top (show 0 < -a by omega)] <;> decide
  · rw [sig_mid h,sig_mid (show -a = 0 by omega)] <;> decide
  · rw [sig_top h,sig_low (show -a < 0 by omega)] <;> decide

theorem sig_scale {k : Int} (h : 0 < k) (a : Int) : sig (k*a) = sig a := by
  rw [sig_mul,sig_top h]
  generalize sig a = u
  revert u
  decide

/-- Three numbers with sum zero are all zero or have both signs. -/
theorem zero_sum {a b c : Int} (h : a+b+c = 0) : zero3 (sig a) (sig b) (sig c) = true := by
  rcases sig_cases a with ⟨i,i'⟩ | ⟨i,i'⟩ | ⟨i,i'⟩ <;>
    rcases sig_cases b with ⟨j,j'⟩ | ⟨j,j'⟩ | ⟨j,j'⟩ <;>
    rcases sig_cases c with ⟨k,k'⟩ | ⟨k,k'⟩ | ⟨k,k'⟩ <;>
    first
      | (exfalso; omega)
      | (rw [i',j',k'] <;> decide)

theorem bit_num {p : Prop} [Decidable p] {b : Bool} (h : p ↔ b = true) : bit p = num b := by
  unfold bit num
  by_cases k : p
  · rw [ite_eq_left k,ite_eq_left (h.mp k)]
  · rw [ite_eq_right k,ite_eq_right (fun e => k (h.mpr e))]

theorem cut_signs (p q r s : Int) :
    ((p < 0 ∧ 0 < q ∧ 0 < r ∧ s < 0) ∨ (0 < p ∧ q < 0 ∧ r < 0 ∧ 0 < s)) ↔
      cut3 (sig p) (sig q) (sig r) (sig s) = true := by
  unfold cut3
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,is_low,is_top]
  constructor
  · intro h
    omega
  · intro h
    omega

theorem cut_iff (a a' b b' : V3) : CutArc a a' b b' ↔
    cut3 (sig (det a a' b)) (sig (det a a' b')) (sig (det b b' a)) (sig (det b b' a')) = true :=
  cut_signs _ _ _ _

theorem alike_iff {x y : Int} (h : y ≠ 0) : Alike x y ↔ sig x = sig y := by
  unfold Alike
  rcases Int.lt_trichotomy y 0 with k | k | k
  · rw [sig_low k,is_low]
    omega
  · exact absurd k h
  · rw [sig_top k,is_top]
    omega

theorem within_iff {o b c : V3} (h : det o b c ≠ 0) (x : V3) : Within o b c x ↔
    in3 (sig (det x b c)) (sig (det o x c)) (sig (det o b x)) (sig (det o b c)) = true := by
  unfold Within in3
  rw [alike_iff h,alike_iff h,alike_iff h]
  simp only [Bool.and_eq_true,beq_iff_eq]
  exact ⟨fun ⟨x,y,z⟩ => ⟨⟨x,y⟩,z⟩,fun ⟨⟨x,y⟩,z⟩ => ⟨x,y,z⟩⟩

/-! ## The finite tables -/

theorem table_open : ∀ D : Fin 3, D ≠ 1 → ∀ x0 : Fin 3, x0 ≠ 1 → ∀ x1 : Fin 3, x1 ≠ 1 →
    ∀ x2 : Fin 3, x2 ≠ 1 → ∀ y0 : Fin 3, y0 ≠ 1 → ∀ y1 : Fin 3, y1 ≠ 1 →
    ∀ y2 : Fin 3, y2 ≠ 1 → ∀ A : Fin 3, A ≠ 1 →
    zero3 (mul3 D A) (mul3 x2 y1) (neg3 (mul3 x1 y2)) = true →
    ∀ B : Fin 3, zero3 (mul3 D B) (mul3 x0 y2) (neg3 (mul3 x2 y0)) = true →
    ∀ C : Fin 3, zero3 (mul3 D C) (mul3 x1 y0) (neg3 (mul3 x0 y1)) = true →
    zero3 (mul3 x0 A) (mul3 x1 B) (mul3 x2 C) = true →
    zero3 (mul3 y0 A) (mul3 y1 B) (mul3 y2 C) = true →
    ¬(B = 1 ∧ mul3 x0 y0 = 0 ∧ C = x0) → ¬(C = 1 ∧ mul3 x0 y0 = 0 ∧ neg3 B = x0) →
    (num (cut3 A B x2 y2) + num (cut3 B C x0 y0) + num (cut3 C A x1 y1) +
      num (in3 x0 x1 x2 D) + num (in3 y0 y1 y2 D)) % 2 = 0 := by
  decide +kernel

theorem table_side : ∀ D : Fin 3, D ≠ 1 → ∀ s t : Fin 3,
    ((s ≠ 1 ∧ t ≠ 1) ∨ (s = 1 ∧ t = 0) ∨ (t = 1 ∧ s = 0)) →
    ∀ y0 : Fin 3, y0 ≠ 1 → ∀ y1 : Fin 3, y1 ≠ 1 → ∀ y2 : Fin 3, y2 ≠ 1 →
    ∀ A : Fin 3, A ≠ 1 → zero3 A (neg3 (mul3 s y2)) (mul3 t y1) = true →
    (num (cut3 A (mul3 t y0) (mul3 t D) y2) +
      num (cut3 (neg3 (mul3 s y0)) A (mul3 s D) y1) + num (in3 y0 y1 y2 D) +
      num ((s == 2 && t == 2) && y0 == D)) % 2 = 0 := by
  decide +kernel

theorem table_corner : ∀ D : Fin 3, D ≠ 1 → ∀ y0 : Fin 3, y0 ≠ 1 → ∀ y1 : Fin 3, y1 ≠ 1 →
    ∀ y2 : Fin 3, y2 ≠ 1 →
    (num (cut3 (neg3 y1) y0 D y2) + num (in3 y0 y1 y2 D) +
      num (y0 == D && y1 == D)) % 2 = 0 := by
  decide +kernel

/-! ## Determinants -/

theorem det_roll (a b c : V3) : det b c a = det a b c := by
  simp only [det]
  grind

theorem det_turned (a b c : V3) : det a c b = -det a b c := by
  simp only [det]
  grind

def three (r s t : Int) (a b c : V3) : V3 := plus (plus (smul r a) (smul s b)) (smul t c)

theorem cramer (o b c x : V3) :
    smul (det o b c) x = three (det x b c) (det o x c) (det o b x) o b c := by
  simp only [three,det,plus,smul,V3.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> grind

theorem det_three (r s t : Int) (a b c u v : V3) :
    det (three r s t a b c) u v = r*det a u v + s*det b u v + t*det c u v := by
  simp only [three,det,plus,smul]
  grind

theorem det_three' (r s t : Int) (a b c u v : V3) :
    det u v (three r s t a b c) = r*det u v a + s*det u v b + t*det u v c := by
  simp only [three,det,plus,smul]
  grind

theorem det_scale'' (a b c : V3) (s : Int) : det a b (smul s c) = s*det a b c := by
  simp only [det,smul]
  grind

/-- D det(x,y,q) for any q. -/
theorem expand (o b c x y q : V3) : det o b c*det x y q =
    det x b c*det o y q + det o x c*det b y q + det o b x*det c y q := by
  rw [← det_scale x y q (det o b c),cramer o b c x,det_three]

theorem wedge_o (o b c x y : V3) : det o b c*det x y o + det o b x*det o y c +
    -(det o x c*det o b y) = 0 := by
  have e := expand o b c x y o
  have h1 : det o y o = 0 := det_back o y
  have h2 : det b y o = det o b y := det_roll o b y
  have h3 : det c y o = -det o y c := by
    rw [det_roll o c y,det_turned o y c]
  rw [h1,h2,h3,Int.mul_zero,Int.mul_neg] at e
  omega

theorem wedge_b (o b c x y : V3) : det o b c*det x y b + det x b c*det o b y +
    -(det o b x*det y b c) = 0 := by
  have e := expand o b c x y b
  have h1 : det o y b = -det o b y := det_turned o b y
  have h2 : det b y b = 0 := det_back b y
  have h3 : det c y b = det y b c := (det_roll c y b).symm
  rw [h1,h2,h3,Int.mul_zero,Int.mul_neg] at e
  omega

theorem wedge_c (o b c x y : V3) : det o b c*det x y c + det o x c*det y b c +
    -(det x b c*det o y c) = 0 := by
  have e := expand o b c x y c
  have h2 : det b y c = -det y b c := by
    rw [← det_roll b y c,det_turned y b c]
  have h3 : det c y c = 0 := det_back c y
  rw [h2,h3,Int.mul_zero,Int.mul_neg] at e
  omega

theorem flat_x (o b c x y : V3) : det x b c*det x y o + det o x c*det x y b +
    det o b x*det x y c = 0 := by
  rw [← det_three',← cramer,det_scale'',det_back,Int.mul_zero]

theorem flat_y (o b c x y : V3) : det y b c*det x y o + det o y c*det x y b +
    det o b y*det x y c = 0 := by
  rw [← det_three',← cramer,det_scale'',det_last,Int.mul_zero]

theorem four (b c x y : V3) :
    plus (smul (det x b c) y) (smul (-det y b c) x) =
      plus (smul (det x y c) b) (smul (-det x y b) c) := by
  simp only [det,plus,smul,V3.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> grind

/-- If p y - q x is a positive multiple of b and p, q have different signs,
    then b is on the arc. -/
theorem on_arc {x y b c : V3} {p q C B : Int} (clear : Clear x y b)
    (e : plus (smul p y) (smul (-q) x) = plus (smul C b) (smul (-B) c)) (zero : B = 0) :
    ¬((0 < p ∧ q < 0 ∧ 0 < C) ∨ (p < 0 ∧ 0 < q ∧ C < 0)) := by
  rw [zero] at e
  simp only [plus,smul,V3.mk.injEq,Int.neg_mul] at e
  obtain ⟨e1,e2,e3⟩ := e
  rintro (⟨hp,hq,hC⟩ | ⟨hp,hq,hC⟩)
  · apply clear C.toNat (-q).toNat p.toNat (by omega) (by omega)
    have k1 : ((C.toNat : Nat) : Int) = C := by omega
    have k2 : (((-q).toNat : Nat) : Int) = -q := by omega
    have k3 : ((p.toNat : Nat) : Int) = p := by omega
    unfold mix
    rw [k1,k2,k3]
    simp only [plus,smul,V3.mk.injEq,Int.neg_mul]
    refine ⟨?_,?_,?_⟩ <;> omega
  · apply clear (-C).toNat q.toNat (-p).toNat (by omega) (by omega)
    have k1 : (((-C).toNat : Nat) : Int) = -C := by omega
    have k2 : ((q.toNat : Nat) : Int) = q := by omega
    have k3 : (((-p).toNat : Nat) : Int) = -p := by omega
    unfold mix
    rw [k1,k2,k3]
    simp only [plus,smul,V3.mk.injEq,Int.neg_mul]
    refine ⟨?_,?_,?_⟩ <;> omega

/-! ## The three rules -/

theorem nonzero {n : Int} (h : n ≠ 0) : sig n ≠ 1 := fun e => h ((is_mid n).mp e)

theorem mul_low {a b : Fin 3} (h : mul3 a b = 0) : (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) := by
  revert a b
  decide

theorem arc_open : ArcOpen := by
  intro o b c x y hD hx hy hA hb hc
  obtain ⟨x0,x1,x2⟩ := hx
  obtain ⟨y0,y1,y2⟩ := hy
  have z1 := zero_sum (wedge_o o b c x y)
  have z2 := zero_sum (wedge_b o b c x y)
  have z3 := zero_sum (wedge_c o b c x y)
  have z4 := zero_sum (flat_x o b c x y)
  have z5 := zero_sum (flat_y o b c x y)
  simp only [sig_mul,sig_neg] at z1 z2 z3 z4 z5
  have base := four b c x y
  have nb : ¬(sig (det x y b) = 1 ∧ mul3 (sig (det x b c)) (sig (det y b c)) = 0 ∧
      sig (det x y c) = sig (det x b c)) := by
    rintro ⟨h1,h2,h3⟩
    apply on_arc hb base ((is_mid _).mp h1)
    rcases mul_low h2 with ⟨u,v⟩ | ⟨u,v⟩
    · rw [u] at h3
      exact Or.inr ⟨(is_low _).mp u,(is_top _).mp v,(is_low _).mp h3⟩
    · rw [u] at h3
      exact Or.inl ⟨(is_top _).mp u,(is_low _).mp v,(is_top _).mp h3⟩
  have nc : ¬(sig (det x y c) = 1 ∧ mul3 (sig (det x b c)) (sig (det y b c)) = 0 ∧
      neg3 (sig (det x y b)) = sig (det x b c)) := by
    rintro ⟨h1,h2,h3⟩
    have h1' := (is_mid _).mp h1
    have base' : plus (smul (det x b c) y) (smul (-det y b c) x) =
        plus (smul (-det x y b) c) (smul (-det x y c) b) := by
      rw [h1'] at base ⊢
      rw [base]
      simp only [plus,smul,V3.mk.injEq]
      refine ⟨?_,?_,?_⟩ <;> omega
    apply on_arc hc base' h1'
    rw [← sig_neg] at h3
    rcases mul_low h2 with ⟨u,v⟩ | ⟨u,v⟩
    · rw [u] at h3
      exact Or.inr ⟨(is_low _).mp u,(is_top _).mp v,(is_low _).mp h3⟩
    · rw [u] at h3
      exact Or.inl ⟨(is_top _).mp u,(is_low _).mp v,(is_top _).mp h3⟩
  have t := table_open _ (nonzero hD) _ (nonzero x0) _ (nonzero x1) _ (nonzero x2)
    _ (nonzero y0) _ (nonzero y1) _ (nonzero y2) _ (nonzero hA) z1 _ z2 _ z3 z4 z5 nb nc
  rw [bit_num (cut_iff x y o b),bit_num (cut_iff x y b c),bit_num (cut_iff x y c o),
    bit_num (within_iff hD x),bit_num (within_iff hD y),det_roll x b c,det_roll y b c,
    ← det_roll c o x,← det_roll c o y]
  exact t

theorem side_o (o b c y : V3) (s t : Int) : det (plus (smul s b) (smul t c)) y o +
    -(s*det o b y) + t*det o y c = 0 := by
  simp only [det,plus,smul]
  grind

theorem side_b (b c y : V3) (s t : Int) :
    det (plus (smul s b) (smul t c)) y b = t*det y b c := by
  simp only [det,plus,smul]
  grind

theorem side_c (b c y : V3) (s t : Int) :
    det (plus (smul s b) (smul t c)) y c = -(s*det y b c) := by
  simp only [det,plus,smul]
  grind

theorem side_ob (o b c : V3) (s t : Int) :
    det o b (plus (smul s b) (smul t c)) = t*det o b c := by
  simp only [det,plus,smul]
  grind

theorem side_co (o b c : V3) (s t : Int) :
    det c o (plus (smul s b) (smul t c)) = s*det o b c := by
  simp only [det,plus,smul]
  grind

theorem enter_iff {s t x y : Int} (h : y ≠ 0) : ((0 < s ∧ 0 < t) ∧ Alike x y) ↔
    ((sig s == 2 && sig t == 2) && sig x == sig y) = true := by
  rw [alike_iff h]
  simp only [Bool.and_eq_true,beq_iff_eq,is_top]

theorem pair_iff {x y z : Int} (h : z ≠ 0) : (Alike x z ∧ Alike y z) ↔
    (sig x == sig z && sig y == sig z) = true := by
  rw [alike_iff h,alike_iff h]
  simp only [Bool.and_eq_true,beq_iff_eq]

theorem arc_side : ArcSide := by
  intro o b c y s t hD hy st hA
  obtain ⟨y0,y1,y2⟩ := hy
  have z1 := zero_sum (side_o o b c y s t)
  simp only [sig_mul,sig_neg] at z1
  have st' : (sig s ≠ 1 ∧ sig t ≠ 1) ∨ (sig s = 1 ∧ sig t = 0) ∨
      (sig t = 1 ∧ sig s = 0) := by
    rcases st with ⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩
    · exact Or.inl ⟨nonzero i,nonzero j⟩
    · exact Or.inr (Or.inl ⟨sig_mid i,sig_low j⟩)
    · exact Or.inr (Or.inr ⟨sig_mid i,sig_low j⟩)
  have k := table_side _ (nonzero hD) _ _ st' _ (nonzero y0) _ (nonzero y1) _ (nonzero y2)
    _ (nonzero hA) z1
  rw [bit_num (cut_iff _ y o b),bit_num (cut_iff _ y c o),bit_num (within_iff hD y),
    bit_num (enter_iff hD),side_b,side_c,side_ob,side_co,← det_roll c o y]
  simp only [sig_neg,sig_mul]
  exact k

theorem arc_corner : ArcCorner := by
  intro o b c y hD hy
  obtain ⟨y0,y1,y2⟩ := hy
  have k := table_corner _ (nonzero hD) _ (nonzero y0) _ (nonzero y1) _ (nonzero y2)
  have h1 : det c y o = -det o y c := by
    rw [det_roll o c y,det_turned o y c]
  have h2 : det c y b = det y b c := (det_roll c y b).symm
  rw [bit_num (cut_iff c y o b),bit_num (within_iff hD y),bit_num (pair_iff hD),h1,h2,sig_neg]
  exact k

/-! ## Multiples and symmetries -/

theorem cut_scale {k : Int} (h : 0 < k) (a a' b b' : V3) :
    CutArc (smul k a) a' b b' ↔ CutArc a a' b b' := by
  rw [cut_iff,cut_iff,det_scale,det_scale,det_scale'',sig_scale h,sig_scale h,sig_scale h]

theorem cut_comm (a a' b b' : V3) : CutArc a a' b b' ↔ CutArc b b' a a' := by
  unfold CutArc
  constructor
  · intro h
    omega
  · intro h
    omega

theorem cut_back (a a' b b' : V3) : CutArc a a' b b' ↔ CutArc a' a b b' := by
  have e1 : det a' a b = -det a a' b := by
    rw [det_roll b a' a,det_turned b a a',← det_roll b a a']
  have e2 : det a' a b' = -det a a' b' := by
    rw [det_roll b' a' a,det_turned b' a a',← det_roll b' a a']
  unfold CutArc
  rw [e1,e2]
  constructor
  · intro h
    omega
  · intro h
    omega

theorem within_scale {k : Int} (h : 0 < k) {o b c : V3} (hD : det o b c ≠ 0) (x : V3) :
    Within o b c (smul k x) ↔ Within o b c x := by
  rw [within_iff hD,within_iff hD,det_scale,det_scale',det_scale'',sig_scale h,
    sig_scale h,sig_scale h]

theorem off_scale {k : Int} (h : 0 < k) (o b c x : V3) :
    Off o b c (smul k x) ↔ Off o b c x := by
  have e : ∀ n : Int, k*n ≠ 0 ↔ n ≠ 0 := by
    intro n
    constructor
    · intro i j
      exact i (by rw [j,Int.mul_zero])
    · intro i j
      rcases Int.mul_eq_zero.mp j with z | z
      · omega
      · exact i z
  unfold Off
  rw [det_scale,det_scale',det_scale'',e,e,e]

#print axioms arc_open
#print axioms arc_side
#print axioms arc_corner
#print axioms cut_scale
#print axioms cut_back
#print axioms within_scale
end KT84.Arc
