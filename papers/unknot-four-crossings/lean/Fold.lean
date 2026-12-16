import KT84Check_K76

/- A test for one change of a closed polygon in space: a vertex is put in
   or taken out, and a plane separates the flat triangle from every other
   edge up to the two corners a and b. The test only compares integers.
   Every accepted step is a step of SpaceEq of KT84Actual_K72. -/
namespace KT84.Fold
open KT84.Actual
set_option maxHeartbeats 4000000

/-! ## Integers by their two constructors -/

def below : Int → Int → Bool
  | .ofNat m, .ofNat n => Bool.not (Nat.ble n m)
  | .ofNat _, .negSucc _ => false
  | .negSucc _, .ofNat _ => true
  | .negSucc m, .negSucc n => Bool.not (Nat.ble m n)

def same : Int → Int → Bool
  | .ofNat m, .ofNat n => Nat.beq m n
  | .ofNat _, .negSucc _ => false
  | .negSucc _, .ofNat _ => false
  | .negSucc m, .negSucc n => Nat.beq m n

def off : Int → Bool
  | .ofNat n => Bool.not (Nat.beq n 0)
  | .negSucc _ => true

theorem not_ble (n m : Nat) : Bool.not (Nat.ble n m) = true ↔ m < n := by
  cases h : Nat.ble n m with
  | true =>
    have k := Nat.le_of_ble_eq_true h
    constructor
    · intro z
      exact absurd z (by decide)
    · intro z
      omega
  | false =>
    constructor
    · intro _
      apply Classical.byContradiction
      intro z
      have k : Nat.ble n m = true := Nat.ble_eq_true_of_le (by omega)
      rw [h] at k
      exact absurd k (by decide)
    · intro _
      rfl

theorem below_iff (x y : Int) : below x y = true ↔ x < y := by
  cases x with
  | ofNat m =>
    cases y with
    | ofNat n =>
      have k := not_ble n m
      have s : below (Int.ofNat m) (Int.ofNat n) = Bool.not (Nat.ble n m) := rfl
      rw [s]
      refine k.trans ?_
      show m < n ↔ (m : Int) < (n : Int)
      constructor <;> intro h <;> omega
    | negSucc n =>
      have s : below (Int.ofNat m) (Int.negSucc n) = false := rfl
      rw [s,Int.negSucc_eq]
      show false = true ↔ (m : Int) < -((n : Int)+1)
      constructor
      · intro h
        exact absurd h (by decide)
      · intro h
        omega
  | negSucc m =>
    cases y with
    | ofNat n =>
      have s : below (Int.negSucc m) (Int.ofNat n) = true := rfl
      rw [s,Int.negSucc_eq]
      show true = true ↔ -((m : Int)+1) < (n : Int)
      constructor
      · intro _
        omega
      · intro _
        rfl
    | negSucc n =>
      have k := not_ble m n
      have s : below (Int.negSucc m) (Int.negSucc n) = Bool.not (Nat.ble m n) := rfl
      rw [s,Int.negSucc_eq,Int.negSucc_eq]
      refine k.trans ?_
      constructor <;> intro h <;> omega

theorem same_eq {x y : Int} (h : same x y = true) : x = y := by
  cases x with
  | ofNat m =>
    cases y with
    | ofNat n =>
      have k : m = n := Nat.eq_of_beq_eq_true h
      rw [k]
    | negSucc n => exact absurd (show false = true from h) (by decide)
  | negSucc m =>
    cases y with
    | ofNat n => exact absurd (show false = true from h) (by decide)
    | negSucc n =>
      have k : m = n := Nat.eq_of_beq_eq_true h
      rw [k]

theorem off_ne {x : Int} (h : off x = true) : x ≠ 0 := by
  intro e
  rw [e] at h
  exact absurd h (by decide)

/-! ## Vectors -/

def at3 (p a : V3) : Bool := same p.x a.x && (same p.y a.y && same p.z a.z)
def dt (w a : V3) : Int :=
  Int.add (Int.add (Int.mul w.x a.x) (Int.mul w.y a.y)) (Int.mul w.z a.z)
def sb (a b : V3) : V3 := ⟨Int.sub a.x b.x,Int.sub a.y b.y,Int.sub a.z b.z⟩
def cr (a b : V3) : V3 :=
  ⟨Int.sub (Int.mul a.y b.z) (Int.mul a.z b.y),Int.sub (Int.mul a.z b.x) (Int.mul a.x b.z),
    Int.sub (Int.mul a.x b.y) (Int.mul a.y b.x)⟩
def live (n : V3) : Bool := off n.x || (off n.y || off n.z)

theorem at3_eq {p a : V3} (h : at3 p a = true) : p = a := by
  unfold at3 at h
  rw [Bool.and_eq_true,Bool.and_eq_true] at h
  obtain ⟨x,y,z⟩ := h
  have ex := same_eq x
  have ey := same_eq y
  have ez := same_eq z
  cases p with
  | mk p1 p2 p3 =>
    cases a with
    | mk a1 a2 a3 =>
      have e1 : p1 = a1 := ex
      have e2 : p2 = a2 := ey
      have e3 : p3 = a3 := ez
      rw [e1,e2,e3]

theorem dt_eq (w a : V3) : dt w a = dot w a := rfl

theorem zero3 {p : V3} (x : p.x = 0) (y : p.y = 0) (z : p.z = 0) : p = ⟨0,0,0⟩ := by
  cases p with
  | mk p1 p2 p3 =>
    have e1 : p1 = 0 := x
    have e2 : p2 = 0 := y
    have e3 : p3 = 0 := z
    rw [e1,e2,e3]

theorem dot_smul (w a : V3) (s : Int) : dot w (smul s a) = s*dot w a := by
  simp only [dot,smul]
  grind

theorem dot_neg (w a : V3) : dot (smul (-1) w) a = -(dot w a) := by
  simp only [dot,smul]
  grind

theorem mix_comm (x y : Nat) (p q : V3) : mix x y p q = mix y x q p := by
  have e1 := Int.add_comm ((x : Int)*p.x) ((y : Int)*q.x)
  have e2 := Int.add_comm ((x : Int)*p.y) ((y : Int)*q.y)
  have e3 := Int.add_comm ((x : Int)*p.z) ((y : Int)*q.z)
  show V3.mk ((x : Int)*p.x+(y : Int)*q.x) ((x : Int)*p.y+(y : Int)*q.y)
      ((x : Int)*p.z+(y : Int)*q.z) =
    V3.mk ((y : Int)*q.x+(x : Int)*p.x) ((y : Int)*q.y+(x : Int)*p.y)
      ((y : Int)*q.z+(x : Int)*p.z)
  rw [e1,e2,e3]

/-! ## The triangle -/

theorem lean3 {r s t a c b : Int} (z : r+s+t = 0) (e : r*a+s*c+t*b = 0) :
    s*(c-a)+t*(b-a) = 0 := by
  have k : s*(c-a)+t*(b-a) = (r*a+s*c+t*b)-(r+s+t)*a := by grind
  rw [k,e,z,Int.zero_mul,Int.sub_self]

theorem pair0 {u v p q s t : Int} (y : s*u+t*p = 0) (z : s*v+t*q = 0) :
    s*(u*q-v*p) = 0 ∧ t*(u*q-v*p) = 0 := by
  constructor
  · have k : s*(u*q-v*p) = q*(s*u+t*p)-p*(s*v+t*q) := by grind
    rw [k,y,z,Int.mul_zero,Int.mul_zero,Int.sub_self]
  · have k : t*(u*q-v*p) = u*(s*v+t*q)-v*(s*u+t*p) := by grind
    rw [k,y,z,Int.mul_zero,Int.mul_zero,Int.sub_self]

theorem shape {a b c : V3} (h : live (cr (sb c a) (sb b a)) = true) : Triangle a c b := by
  intro r s t z e
  have ex : r*a.x+s*c.x+t*b.x = 0 := congrArg V3.x e
  have ey : r*a.y+s*c.y+t*b.y = 0 := congrArg V3.y e
  have ez : r*a.z+s*c.z+t*b.z = 0 := congrArg V3.z e
  have X := lean3 z ex
  have Y := lean3 z ey
  have Z := lean3 z ez
  have hx := pair0 Y Z
  have hy := pair0 Z X
  have hz := pair0 X Y
  have st : s = 0 ∧ t = 0 := by
    unfold live at h
    rw [Bool.or_eq_true,Bool.or_eq_true] at h
    rcases h with h | h | h
    · have n : (c.y-a.y)*(b.z-a.z)-(c.z-a.z)*(b.y-a.y) ≠ 0 := off_ne h
      exact ⟨(Int.mul_eq_zero.mp hx.1).resolve_right n,(Int.mul_eq_zero.mp hx.2).resolve_right n⟩
    · have n : (c.z-a.z)*(b.x-a.x)-(c.x-a.x)*(b.z-a.z) ≠ 0 := off_ne h
      exact ⟨(Int.mul_eq_zero.mp hy.1).resolve_right n,(Int.mul_eq_zero.mp hy.2).resolve_right n⟩
    · have n : (c.x-a.x)*(b.y-a.y)-(c.y-a.y)*(b.x-a.x) ≠ 0 := off_ne h
      exact ⟨(Int.mul_eq_zero.mp hz.1).resolve_right n,(Int.mul_eq_zero.mp hz.2).resolve_right n⟩
  obtain ⟨s0,t0⟩ := st
  exact ⟨by omega,s0,t0⟩

/-- The segment p q meets the triangle a c b at most in a or in b. -/
def Miss (a c b p q : V3) : Prop := ∀ x y r s t : Nat, 0 < x+y →
  smul ((r+s+t : Nat) : Int) (mix x y p q) = smul ((x+y : Nat) : Int) (tri r s t a c b) →
  s = 0 ∧ (r = 0 ∨ t = 0)

theorem pin {x y r s t fp fq fa fc fb M : Int} (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 0 ≤ r)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (n : 0 < r+s+t) (m : 0 < x+y) (ha : fa ≤ M) (hc : fc ≤ M)
    (hb : fb ≤ M) (hp : M ≤ fp) (hq : M ≤ fq)
    (e : (r+s+t)*(x*fp+y*fq) = (x+y)*(r*fa+s*fc+t*fb)) :
    x*(fp-M) = 0 ∧ y*(fq-M) = 0 ∧ r*(M-fa) = 0 ∧ s*(M-fc) = 0 ∧ t*(M-fb) = 0 := by
  have a1 := Int.mul_nonneg hx (show 0 ≤ fp-M by omega)
  have a2 := Int.mul_nonneg hy (show 0 ≤ fq-M by omega)
  have a3 := Int.mul_nonneg hr (show 0 ≤ M-fa by omega)
  have a4 := Int.mul_nonneg hs (show 0 ≤ M-fc by omega)
  have a5 := Int.mul_nonneg ht (show 0 ≤ M-fb by omega)
  have X : 0 ≤ x*(fp-M)+y*(fq-M) := by omega
  have Y : 0 ≤ r*(M-fa)+s*(M-fc)+t*(M-fb) := by omega
  have i : (r+s+t)*(x*(fp-M)+y*(fq-M)) + (x+y)*(r*(M-fa)+s*(M-fc)+t*(M-fb)) =
      (r+s+t)*(x*fp+y*fq)-(x+y)*(r*fa+s*fc+t*fb) := by grind
  rw [e,Int.sub_self] at i
  have p1 := Int.mul_nonneg (show 0 ≤ r+s+t by omega) X
  have p2 := Int.mul_nonneg (show 0 ≤ x+y by omega) Y
  have q1 : (r+s+t)*(x*(fp-M)+y*(fq-M)) = 0 := by omega
  have q2 : (x+y)*(r*(M-fa)+s*(M-fc)+t*(M-fb)) = 0 := by omega
  have u1 := (Int.mul_eq_zero.mp q1).resolve_left (by omega)
  have u2 := (Int.mul_eq_zero.mp q2).resolve_left (by omega)
  refine ⟨by omega,by omega,by omega,by omega,by omega⟩

theorem line1 {r s t x y q a c b : Int} (hy : y = 0)
    (e : (r+s+t)*(x*a+y*q) = (x+y)*(r*a+s*c+t*b)) :
    (-(x*(s+t)))*a+(x*s)*c+(x*t)*b = 0 := by
  subst hy
  have k : (-(x*(s+t)))*a+(x*s)*c+(x*t)*b =
      (x+0)*(r*a+s*c+t*b)-(r+s+t)*(x*a+0*q) := by grind
  rw [k,e,Int.sub_self]

theorem line2 {r s t x y q a c b : Int} (hy : y = 0)
    (e : (r+s+t)*(x*b+y*q) = (x+y)*(r*a+s*c+t*b)) :
    (x*r)*a+(x*s)*c+(-(x*(r+s)))*b = 0 := by
  subst hy
  have k : (x*r)*a+(x*s)*c+(-(x*(r+s)))*b =
      (x+0)*(r*a+s*c+t*b)-(r+s+t)*(x*b+0*q) := by grind
  rw [k,e,Int.sub_self]

theorem corner {a c b p q : V3} (sh : Triangle a c b) {x y r s t : Nat} (px : 0 < x)
    (py : y = 0) (h : p = a ∨ p = b)
    (e : smul ((r+s+t : Nat) : Int) (mix x y p q) =
      smul ((x+y : Nat) : Int) (tri r s t a c b)) : s = 0 ∧ (r = 0 ∨ t = 0) := by
  have ex : ((r+s+t : Nat) : Int)*((x : Int)*p.x+(y : Int)*q.x) =
      ((x+y : Nat) : Int)*((r : Int)*a.x+(s : Int)*c.x+(t : Int)*b.x) := congrArg V3.x e
  have ey : ((r+s+t : Nat) : Int)*((x : Int)*p.y+(y : Int)*q.y) =
      ((x+y : Nat) : Int)*((r : Int)*a.y+(s : Int)*c.y+(t : Int)*b.y) := congrArg V3.y e
  have ez : ((r+s+t : Nat) : Int)*((x : Int)*p.z+(y : Int)*q.z) =
      ((x+y : Nat) : Int)*((r : Int)*a.z+(s : Int)*c.z+(t : Int)*b.z) := congrArg V3.z e
  simp only [Int.natCast_add] at ex ey ez
  have y0 : (y : Int) = 0 := by omega
  have drop : ∀ {n : Nat}, (x : Int)*(n : Int) = 0 → n = 0 := by
    intro n k
    rcases Int.mul_eq_zero.mp k with k | k <;> omega
  rcases h with h | h
  · rw [h] at ex ey ez
    have sum : (-((x : Int)*((s : Int)+(t : Int))))+(x : Int)*(s : Int)+(x : Int)*(t : Int) = 0 := by
      grind
    have z := sh (-((x : Int)*((s : Int)+(t : Int)))) ((x : Int)*(s : Int)) ((x : Int)*(t : Int)) sum
      (zero3 (line1 y0 ex) (line1 y0 ey) (line1 y0 ez))
    exact ⟨drop z.2.1,Or.inr (drop z.2.2)⟩
  · rw [h] at ex ey ez
    have sum : (x : Int)*(r : Int)+(x : Int)*(s : Int)+(-((x : Int)*((r : Int)+(s : Int)))) = 0 := by
      grind
    have z := sh ((x : Int)*(r : Int)) ((x : Int)*(s : Int)) (-((x : Int)*((r : Int)+(s : Int)))) sum
      (zero3 (line2 y0 ex) (line2 y0 ey) (line2 y0 ez))
    exact ⟨drop z.2.1,Or.inl (drop z.1)⟩

theorem miss {w a c b p q : V3} {M : Int} (sh : Triangle a c b) (ha : dot w a ≤ M)
    (hc : dot w c ≤ M) (hb : dot w b ≤ M) (hp : M ≤ dot w p) (hq : M ≤ dot w q)
    (why : (M < dot w p ∧ M < dot w q) ∨ (M < dot w q ∧ (p = a ∨ p = b)) ∨
      (M < dot w p ∧ (q = a ∨ q = b)) ∨ (dot w c < M ∧ (dot w a < M ∨ dot w b < M))) :
    Miss a c b p q := by
  intro x y r s t pos e
  by_cases n0 : r+s+t = 0
  · omega
  have k := congrArg (dot w) e
  rw [dot_smul,dot_smul,dot_mix,dot_tri] at k
  simp only [Int.natCast_add] at k
  obtain ⟨z1,z2,z3,z4,z5⟩ := pin (x := (x : Int)) (y := (y : Int)) (r := (r : Int))
    (s := (s : Int)) (t := (t : Int)) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) ha hc hb hp hq k
  have drop : ∀ {n : Nat} {v : Int}, (n : Int)*v = 0 → 0 < v → n = 0 := by
    intro n v h hv
    rcases Int.mul_eq_zero.mp h with h | h <;> omega
  rcases why with ⟨h1,h2⟩ | ⟨h2,h⟩ | ⟨h1,h⟩ | ⟨h3,h⟩
  · have x0 := drop z1 (by omega)
    have y0 := drop z2 (by omega)
    omega
  · have y0 := drop z2 (by omega)
    exact corner sh (by omega) y0 h e
  · have x0 := drop z1 (by omega)
    rw [mix_comm,Nat.add_comm x y] at e
    exact corner sh (by omega) x0 h e
  · have s0 := drop z4 (by omega)
    rcases h with h | h
    · exact ⟨s0,Or.inl (drop z3 (by omega))⟩
    · exact ⟨s0,Or.inr (drop z5 (by omega))⟩

/-! ## One plane -/

def big (x y : Int) : Int := cond (below x y) y x

theorem big_le (x y : Int) : x ≤ big x y ∧ y ≤ big x y := by
  unfold big
  cases h : below x y with
  | true =>
    have k := (below_iff x y).mp h
    show x ≤ y ∧ y ≤ y
    omega
  | false =>
    have k : ¬x < y := by
      intro z
      rw [(below_iff x y).mpr z] at h
      exact absurd h (by decide)
    show x ≤ x ∧ y ≤ x
    omega

def top (fa fc fb M : Int) : Bool := below fc M && (below fa M || below fb M)

def high1 (M fa fc fb fp fq : Int) (pe qe : Bool) : Bool :=
  cond (below M fp)
    (cond (below M fq) true (same M fq && (qe || top fa fc fb M)))
    (same M fp && cond (below M fq) (pe || top fa fc fb M) (same M fq && top fa fc fb M))

def high (fa fc fb fp fq : Int) (pe qe : Bool) : Bool :=
  high1 (big (big fa fc) fb) fa fc fb fp fq pe qe

theorem top_why {fa fc fb M : Int} (h : top fa fc fb M = true) :
    fc < M ∧ (fa < M ∨ fb < M) := by
  unfold top at h
  simp only [Bool.and_eq_true,Bool.or_eq_true,below_iff] at h
  exact h

theorem high1_why {M fa fc fb fp fq : Int} {pe qe : Bool}
    (h : high1 M fa fc fb fp fq pe qe = true) :
    M ≤ fp ∧ M ≤ fq ∧ ((M < fp ∧ M < fq) ∨ (M < fq ∧ pe = true) ∨ (M < fp ∧ qe = true) ∨
      (fc < M ∧ (fa < M ∨ fb < M))) := by
  unfold high1 at h
  cases u : below M fp with
  | true =>
    have hu := (below_iff _ _).mp u
    cases v : below M fq with
    | true =>
      have hv := (below_iff _ _).mp v
      exact ⟨by omega,by omega,Or.inl ⟨hu,hv⟩⟩
    | false =>
      rw [u,v] at h
      have k : (same M fq && (qe || top fa fc fb M)) = true := h
      rw [Bool.and_eq_true,Bool.or_eq_true] at k
      obtain ⟨z,k⟩ := k
      have z := same_eq z
      refine ⟨by omega,by omega,?_⟩
      rcases k with k | k
      · exact Or.inr (Or.inr (Or.inl ⟨hu,k⟩))
      · exact Or.inr (Or.inr (Or.inr (top_why k)))
  | false =>
    cases v : below M fq with
    | true =>
      have hv := (below_iff _ _).mp v
      rw [u,v] at h
      have k : (same M fp && (pe || top fa fc fb M)) = true := h
      rw [Bool.and_eq_true,Bool.or_eq_true] at k
      obtain ⟨z,k⟩ := k
      have z := same_eq z
      refine ⟨by omega,by omega,?_⟩
      rcases k with k | k
      · exact Or.inr (Or.inl ⟨hv,k⟩)
      · exact Or.inr (Or.inr (Or.inr (top_why k)))
    | false =>
      rw [u,v] at h
      have k : (same M fp && (same M fq && top fa fc fb M)) = true := h
      rw [Bool.and_eq_true,Bool.and_eq_true] at k
      obtain ⟨z1,z2,k⟩ := k
      have z1 := same_eq z1
      have z2 := same_eq z2
      exact ⟨by omega,by omega,Or.inr (Or.inr (Or.inr (top_why k)))⟩

theorem high_miss {w a c b p q : V3} {pe qe : Bool} (sh : Triangle a c b)
    (hp : pe = true → p = a ∨ p = b) (hq : qe = true → q = a ∨ q = b)
    (h : high (dot w a) (dot w c) (dot w b) (dot w p) (dot w q) pe qe = true) :
    Miss a c b p q := by
  obtain ⟨l1,l2,why⟩ := high1_why h
  have b1 := big_le (dot w a) (dot w c)
  have b2 := big_le (big (dot w a) (dot w c)) (dot w b)
  refine miss sh (Int.le_trans b1.1 b2.1) (Int.le_trans b1.2 b2.1) b2.2 l1 l2 ?_
  rcases why with k | ⟨k,i⟩ | ⟨k,i⟩ | k
  · exact Or.inl k
  · exact Or.inr (Or.inl ⟨k,hp i⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨k,hq i⟩))
  · exact Or.inr (Or.inr (Or.inr k))

def sep (a c b p q : V3) (pe qe : Bool) (w : V3) : Bool :=
  high (dt w a) (dt w c) (dt w b) (dt w p) (dt w q) pe qe ||
    high (Int.neg (dt w a)) (Int.neg (dt w c)) (Int.neg (dt w b)) (Int.neg (dt w p))
      (Int.neg (dt w q)) pe qe

theorem sep_miss {w a c b p q : V3} {pe qe : Bool} (sh : Triangle a c b)
    (hp : pe = true → p = a ∨ p = b) (hq : qe = true → q = a ∨ q = b)
    (h : sep a c b p q pe qe w = true) : Miss a c b p q := by
  unfold sep at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact high_miss (w := w) sh hp hq h
  · refine high_miss (w := smul (-1) w) sh hp hq ?_
    rw [dot_neg,dot_neg,dot_neg,dot_neg,dot_neg]
    exact h

/-! ## One edge, then all edges -/

def tip (a b p : V3) : Bool := at3 p a || at3 p b

theorem tip_eq {a b p : V3} (h : tip a b p = true) : p = a ∨ p = b := by
  unfold tip at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact Or.inl (at3_eq h)
  · exact Or.inr (at3_eq h)

/-- Seven planes are tried in order. Any of them is enough. -/
def edge (n ca bc ab a c b p q : V3) : Bool :=
  sep a c b p q (tip a b p) (tip a b q) n ||
  (sep a c b p q (tip a b p) (tip a b q) (cr (sb q p) ca) ||
  (sep a c b p q (tip a b p) (tip a b q) (cr (sb q p) bc) ||
  (sep a c b p q (tip a b p) (tip a b q) (cr (sb q p) ab) ||
  (sep a c b p q (tip a b p) (tip a b q) (cr n ca) ||
  (sep a c b p q (tip a b p) (tip a b q) (cr n bc) ||
  sep a c b p q (tip a b p) (tip a b q) (cr n ab))))))

theorem edge_miss {n ca bc ab a c b p q : V3} (sh : Triangle a c b)
    (h : edge n ca bc ab a c b p q = true) : Miss a c b p q := by
  unfold edge at h
  simp only [Bool.or_eq_true] at h
  rcases h with h | h | h | h | h | h | h <;> exact sep_miss sh tip_eq tip_eq h

def walk (f : V3 → V3 → Bool) (a : V3) : V3 → List V3 → Bool
  | p, [] => f p a
  | p, q::r => f p q && walk f a q r

theorem walk_get (f : V3 → V3 → Bool) (a : V3) (l : List V3) : ∀ p, walk f a p l = true →
    ∀ k, k < l.length+1 →
      f ((p::l)[k]?.getD ⟨0,0,0⟩) ((l++[a])[k]?.getD ⟨0,0,0⟩) = true := by
  induction l with
  | nil =>
    intro p h k hk
    have e : k = 0 := by
      rw [List.length_nil] at hk
      omega
    subst e
    exact h
  | cons q r ih =>
    intro p h k hk
    have h' : (f p q && walk f a q r) = true := h
    rw [Bool.and_eq_true] at h'
    cases k with
    | zero => exact h'.1
    | succ k =>
      exact ih q h'.2 k (by
        rw [List.length_cons] at hk
        omega)

theorem vert_at {P : Knot} {k : Nat} (h : k < P.length) : vert P k = P[k]?.getD ⟨0,0,0⟩ :=
  congrArg (fun n : Nat => (P[n]?).getD ⟨0,0,0⟩) (Nat.mod_eq_of_lt h)

/-- The next vertex, with the first one after the last. -/
theorem vert_next (a : V3) (r : List V3) {k : Nat} (h : k < r.length+1) :
    vert (a::r) (k+1) = (r++[a])[k]?.getD ⟨0,0,0⟩ := by
  have L : (a::r).length = r.length+1 := rfl
  by_cases m : k < r.length
  · rw [List.getElem?_append_left m]
    exact vert_at (P := a::r) (k := k+1) (by omega)
  · have z : k = r.length := by omega
    subst z
    have u : (r.length+1)%(a::r).length = 0 := Nat.mod_self _
    rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
    exact congrArg (fun n : Nat => ((a::r)[n]?).getD ⟨0,0,0⟩) u

theorem flat {f : V3 → V3 → Bool} {a b c : V3} {r : List V3} (w : walk f a b r = true)
    (ok : ∀ p q, f p q = true → Miss a c b p q) : Flat (a::b::r) 0 c := by
  intro j hj ne x y i s t pos e
  have L : (a::b::r).length = r.length+2 := rfl
  obtain ⟨k,rfl⟩ : ∃ k, j = k+1 := ⟨j-1,by omega⟩
  have g := ok _ _ (walk_get f a r b w k (by omega))
  have p1 : vert (a::b::r) (k+1) = (b::r)[k]?.getD ⟨0,0,0⟩ := vert_at hj
  have p2 : vert (a::b::r) (k+1+1) = (r++[a])[k]?.getD ⟨0,0,0⟩ :=
    vert_next a (b::r) (k := k+1) (by
      rw [List.length_cons]
      omega)
  have q0 : vert (a::b::r) 0 = a := vert_at (P := a::b::r) (k := 0) (by omega)
  have q1 : vert (a::b::r) (0+1) = b := vert_at (P := a::b::r) (k := 0+1) (by omega)
  rw [p1,p2,q0,q1] at e
  exact g x y i s t pos e

/-! ## One step -/

def goodN (n ca bc ab a c b : V3) (r : List V3) : Bool :=
  live n && walk (edge n ca bc ab a c b) a b r

/-- The triangle a c b is flat against the polygon a b r. -/
def good (a c b : V3) (r : List V3) : Bool :=
  goodN (cr (sb c a) (sb b a)) (sb c a) (sb b c) (sb a b) a c b r

theorem good_space {a b c : V3} {r : List V3} (h : good a c b r = true) :
    SpaceEq (a::b::r) (a::c::b::r) := by
  unfold good goodN at h
  rw [Bool.and_eq_true] at h
  have sh := shape h.1
  have L : (a::b::r).length = r.length+2 := rfl
  have q0 : vert (a::b::r) 0 = a := vert_at (P := a::b::r) (k := 0) (by omega)
  have q1 : vert (a::b::r) (0+1) = b := vert_at (P := a::b::r) (k := 0+1) (by omega)
  have t := SpaceEq.fold (a::b::r) 0 c (by omega) (Or.inl (by
    rw [q0,q1]
    exact sh)) (flat h.2 (fun _ _ k => edge_miss sh k))
  exact t

def add (c : V3) : Knot → Option Knot
  | a::b::r => cond (good a c b r) (some (a::c::b::r)) none
  | _ => none

def drop1 : Knot → Option Knot
  | a::c::b::r => cond (good a c b r) (some (a::b::r)) none
  | _ => none

def act (P : Knot) : Option V3 → Option Knot
  | some c => add c P
  | none => drop1 P

/-- Turn left by o.1, then put in o.2 after the first vertex, or take the
    second vertex out. -/
def go (P : Knot) (o : Nat × Option V3) : Option Knot :=
  act (P.drop o.1 ++ P.take o.1) o.2

def run : Knot → List (Nat × Option V3) → Option Knot
  | P, [] => some P
  | P, o::l => match go P o with
    | some Q => run Q l
    | none => none

theorem add_sound {c : V3} {P Q : Knot} (h : add c P = some Q) : SpaceEq P Q := by
  cases P with
  | nil =>
    have k : (none : Option Knot) = some Q := h
    cases k
  | cons a P =>
    cases P with
    | nil =>
      have k : (none : Option Knot) = some Q := h
      cases k
    | cons b r =>
      have k : cond (good a c b r) (some (a::c::b::r)) none = some Q := h
      cases g : good a c b r with
      | true =>
        rw [g] at k
        have e : a::c::b::r = Q := Option.some.inj (show some (a::c::b::r) = some Q from k)
        rw [← e]
        exact good_space g
      | false =>
        rw [g] at k
        have k' : (none : Option Knot) = some Q := k
        cases k'

theorem drop1_sound {P Q : Knot} (h : drop1 P = some Q) : SpaceEq P Q := by
  cases P with
  | nil =>
    have k : (none : Option Knot) = some Q := h
    cases k
  | cons a P =>
    cases P with
    | nil =>
      have k : (none : Option Knot) = some Q := h
      cases k
    | cons c P =>
      cases P with
      | nil =>
        have k : (none : Option Knot) = some Q := h
        cases k
      | cons b r =>
        have k : cond (good a c b r) (some (a::b::r)) none = some Q := h
        cases g : good a c b r with
        | true =>
          rw [g] at k
          have e : a::b::r = Q := Option.some.inj (show some (a::b::r) = some Q from k)
          rw [← e]
          exact SpaceEq.sym (good_space g)
        | false =>
          rw [g] at k
          have k' : (none : Option Knot) = some Q := k
          cases k'

theorem go_sound {P Q : Knot} {o : Nat × Option V3} (h : go P o = some Q) : SpaceEq P Q := by
  have t := SpaceEq.turn (P.take o.1) (P.drop o.1)
  rw [List.take_append_drop] at t
  refine SpaceEq.trans t ?_
  unfold go at h
  cases k : o.2 with
  | some c =>
    rw [k] at h
    exact add_sound h
  | none =>
    rw [k] at h
    exact drop1_sound h

theorem run_sound (l : List (Nat × Option V3)) : ∀ P Q, run P l = some Q → SpaceEq P Q := by
  induction l with
  | nil =>
    intro P Q h
    have e : P = Q := Option.some.inj (show some P = some Q from h)
    rw [e]
    exact SpaceEq.refl Q
  | cons o l ih =>
    intro P Q h
    cases g : go P o with
    | some R =>
      have k : run P (o::l) = run R l := by
        simp only [run,g]
      rw [k] at h
      exact SpaceEq.trans (go_sound g) (ih R Q h)
    | none =>
      have k : run P (o::l) = none := by
        simp only [run,g]
      rw [k] at h
      cases h

def alike : Knot → Knot → Bool
  | [], [] => true
  | [], _::_ => false
  | _::_, [] => false
  | a::p, b::q => at3 a b && alike p q

theorem alike_eq (P : Knot) : ∀ Q, alike P Q = true → P = Q := by
  induction P with
  | nil =>
    intro Q h
    cases Q with
    | nil => rfl
    | cons b q => exact absurd (show false = true from h) (by decide)
  | cons a p ih =>
    intro Q h
    cases Q with
    | nil => exact absurd (show false = true from h) (by decide)
    | cons b q =>
      have k : (at3 a b && alike p q) = true := h
      rw [Bool.and_eq_true] at k
      rw [at3_eq k.1,ih q k.2]

/-- The steps l lead from P to the stated polygon Q. -/
def part (P : Knot) (l : List (Nat × Option V3)) (Q : Knot) : Bool :=
  match run P l with
  | some R => alike R Q
  | none => false

theorem part_sound {P Q : Knot} {l : List (Nat × Option V3)} (h : part P l Q = true) :
    SpaceEq P Q := by
  unfold part at h
  cases g : run P l with
  | some R =>
    rw [g] at h
    have e : R = Q := alike_eq R Q h
    rw [← e]
    exact run_sound l P R g
  | none =>
    rw [g] at h
    exact absurd (show false = true from h) (by decide)

/-- Three points that end a chain. -/
theorem unknot_of {P : Knot} {a b c : V3} (h : SpaceEq P [a,b,c])
    (n : live (cr (sb b a) (sb c a)) = true) : Unknot P :=
  ⟨a,b,c,shape n,h⟩

#print axioms good_space
#print axioms part_sound
#print axioms unknot_of
end KT84.Fold
