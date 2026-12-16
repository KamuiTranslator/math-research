import Segment

/- KT03 R15 G72. Definitions and statements only. Nothing here is a
   proof of an obligation, and no obligation is an axiom.

   The object is a closed polygon in space with integer vertices. Its
   picture on the sphere of rays from the origin is the radial
   projection. An edge projects to an arc of a great circle. The strand
   farther from the origin is the over strand, seen from outside.
   Diagram, visits, hands and faces of the combinatorial model do not
   occur before the definition of Reads.

   Scope: polygonal pictures whose vertices lie on rational rays. Smooth
   pictures and irrational vertices are outside these statements. -/
namespace KT84.Actual
open H7.Raw H7.Raw.Local KT84.Surface KT84.Guarded

structure V3 where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq

def smul (k : Int) (a : V3) : V3 := ⟨k*a.x,k*a.y,k*a.z⟩
def plus (a b : V3) : V3 := ⟨a.x+b.x,a.y+b.y,a.z+b.z⟩
def less (a b : V3) : V3 := ⟨a.x-b.x,a.y-b.y,a.z-b.z⟩
def det (a b c : V3) : Int :=
  a.x*(b.y*c.z-b.z*c.y) - a.y*(b.x*c.z-b.z*c.x) + a.z*(b.x*c.y-b.y*c.x)

/-- If 0 < s+t, the point (s a + t b)/(s+t) of the segment, times s+t. -/
def mix (s t : Nat) (a b : V3) : V3 := plus (smul (s : Int) a) (smul (t : Int) b)
def tri (r s t : Nat) (a c b : V3) : V3 := plus (mix r s a c) (smul (t : Int) b)

abbrev Knot := List V3
def vert (P : Knot) (i : Nat) : V3 := P[i % P.length]?.getD ⟨0,0,0⟩
def scaled (m : Nat) (P : Knot) : Knot := P.map (smul (m : Int))

/-! ## The picture on the sphere -/

/-- Edge i at parameters (a,b) and edge j at (c,d) lie on the same ray. -/
def Hit (P : Knot) (i j a b c d : Nat) : Prop :=
  mix a b (vert P i) (vert P (i+1)) = mix c d (vert P j) (vert P (j+1))

/-- The open arcs meet, and they lie in different planes. -/
def Crosses (P : Knot) (i j : Nat) : Prop :=
  i < P.length ∧ j < P.length ∧
  (∃ a b c d : Nat, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ Hit P i j a b c d) ∧
  det (vert P i) (vert P (i+1)) (vert P (j+1)) ≠ 0

/-- A regular picture of an embedded polygon. -/
structure Generic (P : Knot) : Prop where
  enough : 3 ≤ P.length
  arc : ∀ i, i < P.length → ∀ s t : Int,
    smul s (vert P i) = smul t (vert P (i+1)) → s = 0 ∧ t = 0
  meet : ∀ i j a b c d : Nat, i < P.length → j < P.length → i ≠ j →
    0 < a+b → Hit P i j a b c d →
      Crosses P i j ∨
      ((i+1)%P.length = j ∧ a = 0 ∧ d = 0) ∨
      ((j+1)%P.length = i ∧ b = 0 ∧ c = 0)
  space : ∀ i j a b c d : Nat, Crosses P i j → 0 < a+b →
    Hit P i j a b c d → a+b ≠ c+d
  double : ∀ i j k a b c d e f g h : Nat, Crosses P i j → Crosses P i k →
    j ≠ k → 0 < a+b → 0 < e+f → Hit P i j a b c d → Hit P i k e f g h →
    a*f ≠ e*b

/-- The common vector w gives the two points w/(a+b) and w/(c+d). -/
def Over (P : Knot) (i j : Nat) : Prop :=
  Crosses P i j ∧ ∃ a b c d : Nat, 0 < a+b ∧ Hit P i j a b c d ∧ a+b < c+d

/-- The outward normal, the direction of i and that of j are positive. -/
def Positive (P : Knot) (i j : Nat) : Prop :=
  ∃ a b c d : Nat, 0 < a+b ∧ Hit P i j a b c d ∧
    0 < det (mix a b (vert P i) (vert P (i+1)))
      (less (vert P (i+1)) (vert P i)) (less (vert P (j+1)) (vert P j))

/-- Along edge i the crossing with j comes before the one with k. -/
def Earlier (P : Knot) (i j k : Nat) : Prop :=
  ∃ a b c d e f g h : Nat, 0 < a+b ∧ 0 < e+f ∧
    Hit P i j a b c d ∧ Hit P i k e f g h ∧ b*e < f*a

def Before (P : Knot) (s t : Nat × Nat) : Prop :=
  s.1 < t.1 ∨ (s.1 = t.1 ∧ Earlier P s.1 s.2 t.2)

open Classical in
noncomputable def count (P : Knot) : Nat :=
  ((List.range P.length).flatMap (fun i => (List.range i).map (fun j => (i,j)))).countP
    (fun s => decide (Crosses P s.1 s.2))

/-- One trip around the polygon, starting at vertex 0. A visit (i,j) is
    edge i at its crossing with edge j. Names are any numbering. -/
def Reads (P : Knot) (d : Diagram) : Prop :=
  ∃ (trip : List (Nat × Nat)) (name : Nat → Nat → Nat),
    trip.Nodup ∧ (∀ s, s ∈ trip ↔ Crosses P s.1 s.2) ∧
    trip.Pairwise (Before P) ∧
    (∀ i j, name i j = name j i) ∧
    (∀ i j, Crosses P i j → 0 < name i j ∧ name i j ≤ crossings d) ∧
    (∀ i j k l, Crosses P i j → Crosses P k l → name i j = name k l →
      (i = k ∧ j = l) ∨ (i = l ∧ j = k)) ∧
    trip.length = 2*crossings d ∧ d.visits.length = trip.length ∧
    (∀ (m : Nat) (s : Nat × Nat), trip[m]? = some s →
      (Over P s.1 s.2 → d.visits[m]? = some (Int.ofNat (name s.1 s.2))) ∧
      (Over P s.2 s.1 → d.visits[m]? = some (-Int.ofNat (name s.1 s.2)))) ∧
    (∀ i j, Over P i j →
      (Positive P i j → d.hands[name i j - 1]? = some 1) ∧
      (Positive P j i → d.hands[name i j - 1]? = some (-1)))

/-! ## Isotopy and the three moves -/

/-- Motions through regular pictures. In slide one vertex travels along
    a segment and the picture is regular at every rational time t/(s+t).
    Every picture condition is affine in the moving vertex, or a product
    of two such factors, hence a first failure would occur at a rational
    time as well. -/
inductive Free : Knot → Knot → Prop where
  | turn (A B : Knot) : Free (A++B) (B++A)
  | size (m : Nat) (P : Knot) (pos : 0 < m) : Free P (scaled m P)
  | split (A B : Knot) (u v : V3) (s t : Nat) (hs : 0 < s) (ht : 0 < t) :
      Free (A ++ u :: v :: B)
        (scaled (s+t) A ++ smul ((s+t : Nat) : Int) u :: mix s t u v ::
          smul ((s+t : Nat) : Int) v :: scaled (s+t) B)
  | slide (A B : Knot) (u v : V3)
      (clear : ∀ s t : Nat, 0 < s+t →
        Generic (scaled (s+t) A ++ mix s t u v :: scaled (s+t) B)) :
      Free (A ++ u :: B) (A ++ v :: B)

/-- Replace edge i, from a to b, by the two edges a c and c b. -/
structure Bend (P Q : Knot) (i : Nat) (c : V3) : Prop where
  site : i+1 < P.length
  same : Q = P.take (i+1) ++ c :: P.drop (i+1)
  wide : det (vert P i) c (vert P (i+1)) ≠ 0

/-- Edge j meets the closed spherical triangle a c b, not only at a or b. -/
def Touch (P : Knot) (i : Nat) (c : V3) (j : Nat) : Prop :=
  j < P.length ∧ j ≠ i ∧ ∃ x y r s t : Nat, 0 < x+y ∧
    mix x y (vert P j) (vert P (j+1)) = tri r s t (vert P i) c (vert P (i+1)) ∧
    ¬(s = 0 ∧ (r = 0 ∨ t = 0))

/-- Index in Q of an edge j of P other than i. -/
def moved (i j : Nat) : Nat := if j < i then j else j+1

/-- I: the preceding edge and c b form one empty loop. -/
def One (P Q : Knot) : Prop :=
  ∃ (i : Nat) (c : V3) (e : Nat), Bend P Q i c ∧
    e < P.length ∧ (e+1)%P.length = i ∧ (∀ j, Touch P i c j ↔ j = e) ∧
    Crosses Q (i+1) (moved i e)

/-- II: one foreign strand crosses a c and c b at equal relative height. -/
def Two (P Q : Knot) : Prop :=
  ∃ (i : Nat) (c : V3) (e : Nat), Bend P Q i c ∧
    (∀ j, Touch P i c j ↔ j = e) ∧ ¬Crosses P i e ∧
    Crosses Q i (moved i e) ∧ Crosses Q (i+1) (moved i e) ∧
    ((Over Q i (moved i e) ∧ Over Q (i+1) (moved i e)) ∨
     (Over Q (moved i e) i ∧ Over Q (moved i e) (i+1)))

def Through (P Q : Knot) (i e : Nat) : Prop :=
  Crosses P i e ∧ ∃ k, (k = i ∨ k = i+1) ∧ Crosses Q k (moved i e) ∧
    (Over P i e ↔ Over Q k (moved i e))

/-- III: the strand passes the one crossing of e and f in the triangle.
    The three strands have a top, a middle and a bottom. -/
def Three (P Q : Knot) : Prop :=
  ∃ (i : Nat) (c : V3) (e f : Nat), Bend P Q i c ∧ e ≠ f ∧
    (∀ j, Touch P i c j ↔ j = e ∨ j = f) ∧
    Through P Q i e ∧ Through P Q i f ∧ Crosses P e f ∧
    (∃ x y z w r s t : Nat, 0 < r ∧ 0 < s ∧ 0 < t ∧ Hit P e f x y z w ∧
      mix x y (vert P e) (vert P (e+1)) = tri r s t (vert P i) c (vert P (i+1))) ∧
    ¬(Over P i e ∧ Over P e f ∧ Over P f i) ∧
    ¬(Over P i f ∧ Over P f e ∧ Over P e i)

/-- Isotopy or a Reidemeister move, each in both directions. -/
def Step (P Q : Knot) : Prop :=
  Generic P ∧ Generic Q ∧
    (Free P Q ∨ Free Q P ∨ One P Q ∨ One Q P ∨ Two P Q ∨ Two Q P ∨
      Three P Q ∨ Three Q P)

/-! ## Triviality in space, independent of pictures and moves -/

/-- The solid triangle meets the rest of the polygon only at a or b. -/
def Flat (P : Knot) (i : Nat) (c : V3) : Prop :=
  ∀ j, j < P.length → j ≠ i → ∀ x y r s t : Nat, 0 < x+y →
    smul ((r+s+t : Nat) : Int) (mix x y (vert P j) (vert P (j+1))) =
      smul ((x+y : Nat) : Int) (tri r s t (vert P i) c (vert P (i+1))) →
    s = 0 ∧ (r = 0 ∨ t = 0)

def Triangle (a b c : V3) : Prop :=
  ∀ r s t : Int, r+s+t = 0 →
    plus (plus (smul r a) (smul s b)) (smul t c) = ⟨0,0,0⟩ → r = 0 ∧ s = 0 ∧ t = 0

inductive SpaceEq : Knot → Knot → Prop where
  | refl (P : Knot) : SpaceEq P P
  | sym {P Q : Knot} (h : SpaceEq P Q) : SpaceEq Q P
  | trans {P Q R : Knot} (h : SpaceEq P Q) (k : SpaceEq Q R) : SpaceEq P R
  | turn (A B : Knot) : SpaceEq (A++B) (B++A)
  | size (m : Nat) (P : Knot) (pos : 0 < m) : SpaceEq P (scaled m P)
  | fold (P : Knot) (i : Nat) (c : V3) (site : i+1 < P.length)
      (shape : Triangle (vert P i) c (vert P (i+1)) ∨
        ∃ s t : Nat, 0 < s ∧ 0 < t ∧
          smul ((s+t : Nat) : Int) c = mix s t (vert P i) (vert P (i+1)))
      (clear : Flat P i c) :
      SpaceEq P (P.take (i+1) ++ c :: P.drop (i+1))

def Unknot (P : Knot) : Prop :=
  ∃ a b c : V3, Triangle a b c ∧ SpaceEq P [a,b,c]

/-! ## The claim -/

def Barrier (P : Knot) : Prop :=
  ∀ (Q : Knot) (k : Nat), PeakPath Step count P Q k → count Q ≤ 83 → 88 ≤ k

def MainClaim : Prop :=
  (∃ P, Generic P ∧ Reads P d84 ∧ Unknot P) ∧
  ∀ P, Generic P → Reads P d84 → Barrier P

/-! ## Independent obligations. None is proved in this file. -/

/- (A) from pictures to words -/
def ReadingExists : Prop := ∀ P, Generic P → ∃ d, Reads P d
def ReadingSize : Prop := ∀ P d, Generic P → Reads P d → count P = crossings d
def ReadingUnique : Prop :=
  ∀ P d e, Generic P → Reads P d → Reads P e → Same d e
def ReadingPlanar : Prop := ∀ P d, Generic P → Reads P d → Valid d

/- (B) one actual step to one word step -/
def FreeSame : Prop :=
  ∀ P Q d, Generic P → Generic Q → Free P Q → Reads P d → ∃ e, Reads Q e ∧ Same d e
def OneDown : Prop :=
  ∀ P Q d e, Generic P → Generic Q → One P Q → Reads P d → Reads Q e → Down e d
def TwoDown : Prop :=
  ∀ P Q d e, Generic P → Generic Q → Two P Q → Reads P d → Reads Q e → Down e d
def ThreeSide : Prop :=
  ∀ P Q d e, Generic P → Generic Q → Three P Q → Reads P d → Reads Q e →
    Valid d → Valid e → relation.third d e

/- (C) the given input -/
def InitialActual : Prop := ∃ P, Generic P ∧ Reads P d84 ∧ Unknot P

/- (D) the barrier in the combinatorial model, owned by the kernel room -/
def WordBarrier : Prop :=
  ∀ (z : Diagram) (k : Nat), PeakPath relation.move crossings d84 z k →
    crossings z ≤ 83 → 88 ≤ k

structure Duties : Prop where
  exist : ReadingExists
  size : ReadingSize
  unique : ReadingUnique
  planar : ReadingPlanar
  free : FreeSame
  one : OneDown
  two : TwoDown
  three : ThreeSide
  initial : InitialActual
  floor : WordBarrier

#print axioms MainClaim
#print axioms Duties
end KT84.Actual
