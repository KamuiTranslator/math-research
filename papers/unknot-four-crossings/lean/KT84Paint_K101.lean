import KT84Plane_K75b
import KT84Arc_K100

/- KT03 R24 K101. Statements only: what TwoFace needs about the sphere.
   Nothing here is proved and nothing is an axiom. This replaces K92 and
   K92b. SameSide of K92 was false: its Plain excluded a crossing only at
   the given coefficients, not at their multiples. Compared with K92b the
   point o avoids every great circle through two marks. -/
namespace KT84.Actual
open H7.Raw H7.Raw.Local KT84.Surface
open KamuiKnot.Sphere (faceNext)

/-! ## 1. Strands and their two sides -/

/-- The visit s comes before the point with parameters (a,b) on edge i. -/
def Ahead (P : Knot) (i a b : Nat) (s : Nat × Nat) : Prop :=
  Crosses P s.1 s.2 ∧ (s.1 < i ∨ (s.1 = i ∧
    ∃ e f g h : Nat, 0 < e+f ∧ Hit P i s.2 e f g h ∧ f*a < b*e))

open Classical in
/-- Number of visits before that point. The trip starts at vertex 0. -/
noncomputable def place (P : Knot) (i a b : Nat) : Nat :=
  ((List.range P.length).flatMap (fun k => (List.range P.length).map (fun j => (k,j)))).countP
    (fun s => decide (Ahead P i a b s))

/-- The point with parameters (a,b) on edge i is not a crossing. All
    multiples m are excluded, since (c,e) ranges over natural numbers. -/
def Plain (P : Knot) (i a b : Nat) : Prop :=
  i < P.length ∧ 0 < a ∧ 0 < b ∧
    ∀ m k c e, 0 < m → k < P.length → k ≠ i → ¬Hit P i k (m*a) (m*b) c e

def spot (P : Knot) (i a b : Nat) : V3 := mix a b (vert P i) (vert P (i+1))

/-- A bit for each side of each strand. Strand k lies between the visits
    k-1 and k. Strands 0 and 2n are the same. -/
abbrev Coat := Nat → Bool → Bool

/-- The bit at a dart: odd darts carry left sides, even darts right sides. -/
def Coat.tint (m : Coat) (p : Nat) : Bool :=
  if p%2 = 1 then m ((p+1)/2) true else m (p/2) false

/-- The two darts that meet in a corner of a crossing have the same bit. -/
structure Even (d : Diagram) (m : Coat) : Prop where
  wrap : ∀ s, m (2*crossings d) s = m 0 s
  corner : ∀ p q, faceNext (diagram d) p = some q → m.tint p = m.tint q

def wall (m : Coat) (k : Nat) : Bool := m k true != m k false

/-! ## 2. The bits along an arc from a fixed point -/

/-- A vertex or a crossing point. -/
def Mark (P : Knot) (p : V3) : Prop :=
  (∃ k, k < P.length ∧ p = vert P k) ∨
  ∃ j k a b c e : Nat, Crosses P j k ∧ 0 < a+b ∧ Hit P j k a b c e ∧ p = spot P j a b

/-- p and q lie on one line through the origin. -/
def Level (p q : V3) : Prop := ∃ s t : Int, (s ≠ 0 ∨ t ≠ 0) ∧ smul s p = smul t q

/-- o is on no great circle through two marks. In particular it is on no
    great circle through an edge. Such o exist: finitely many planes. -/
def Apart (P : Knot) (o : V3) : Prop :=
  ∀ p q, Mark P p → Mark P q → ¬Level p q → det o p q ≠ 0

/-- No mark is on the great circle through o and x. -/
def Fair (P : Knot) (o x : V3) : Prop := ∀ p, Mark P p → det o x p ≠ 0

open Classical in
/-- Number of strands with a wall that the open arc from o to x crosses. -/
noncomputable def walls (P : Knot) (m : Coat) (o x : V3) : Nat :=
  (List.range P.length).countP (fun j => decide (∃ s t c e : Nat,
    0 < s ∧ 0 < t ∧ 0 < c ∧ 0 < e ∧ mix s t o x = spot P j c e ∧
      wall m (place P j c e) = true))

/-- The bit found at side s of the strand at x, coming from o. -/
noncomputable def found (P : Knot) (m : Coat) (o : V3) (i a b : Nat) (s : Bool) : Bool :=
  (decide (walls P m o (spot P i a b) % 2 = 1)) !=
    ((decide (0 < det (vert P i) (vert P (i+1)) o) != s) && wall m (place P i a b))

/-- The bits found differ from the bits given by one constant. -/
def Paint : Prop :=
  ∀ P d m o, Generic P → Reads P d → Even d m → Apart P o → ∃ base : Bool,
    ∀ i a b s, Plain P i a b → Fair P o (spot P i a b) →
      (found P m o i a b s != m (place P i a b) s) = base

/-! ## 3. What TwoFace uses -/

/-- The open arc from x to y meets no edge. All multiples are covered. -/
def Blank (P : Knot) (x y : V3) : Prop :=
  ∀ k s t g h : Nat, k < P.length → 0 < s → 0 < t → 0 < g+h →
    mix s t x y ≠ mix g h (vert P k) (vert P (k+1))

/-- The dart that carries one side of strand k. The record has n
    crossings, 4n darts. -/
def sideDart (n k : Nat) (left : Bool) : Nat :=
  if left then (if k = 0 then 4*n-1 else 2*k-1) else (if k = 2*n then 0 else 2*k)

/-- An arc that joins two strands and crosses nothing. -/
structure Bridge (P : Knot) (i a b j c e : Nat) : Prop where
  start : Plain P i a b
  stop : Plain P j c e
  off1 : det (vert P i) (vert P (i+1)) (spot P j c e) ≠ 0
  off2 : det (vert P j) (vert P (j+1)) (spot P i a b) ≠ 0
  blank : Blank P (spot P i a b) (spot P j c e)

/-- The side it leaves from and the side it arrives at are on one face. -/
def SameSide : Prop :=
  ∀ P d table i a b j c e, Generic P → Reads P d → 0 < crossings d →
    KamuiKnot.Sphere.check (diagram d) table = true → Bridge P i a b j c e →
    ∃ w, w ∈ table ∧
      sideDart (crossings d) (place P i a b)
        (decide (0 < det (vert P i) (vert P (i+1)) (spot P j c e))) ∈ w ∧
      sideDart (crossings d) (place P j c e)
        (decide (0 < det (vert P j) (vert P (j+1)) (spot P i a b))) ∈ w

/-- Without crossings the two sides are both left or both right. -/
def SameSide0 : Prop :=
  ∀ P d i a b j c e, Generic P → Reads P d → crossings d = 0 →
    Bridge P i a b j c e →
    (0 < det (vert P i) (vert P (i+1)) (spot P j c e) ↔
      0 < det (vert P j) (vert P (j+1)) (spot P i a b))

end KT84.Actual
