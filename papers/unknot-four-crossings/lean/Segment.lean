import Std

/- KT-H7-R43 v0.3.0-L2, for the raw (non-normalized by reductions) method.
   Copies only the pinned L1 path definitions, Diagram, crossings, and d84.
   The stored set can contain 85-crossing diagrams. Its rank 87 subset need
   not contain every reached 87-crossing state. No normal form or confluence.
   Representatives must account for the same cyclic renaming throughout. -/

namespace H7.Raw

/-- A finite path, indexed by its endpoints and its exact peak count. -/
inductive PeakPath {State : Type} (moves : State → State → Prop)
    (count : State → Nat) : State → State → Nat → Prop where
  | done (s : State) : PeakPath moves count s s (count s)
  | step {s t z : State} {k : Nat} (edge : moves s t)
      (tail : PeakPath moves count t z k) :
      PeakPath moves count s z (Nat.max (count s) k)

theorem start_le_peak {State : Type} {moves : State → State → Prop}
    {count : State → Nat} {s z : State} {k : Nat}
    (path : PeakPath moves count s z k) : count s ≤ k := by
  cases path with
  | done _ => exact Nat.le_refl _
  | step _ _ => exact Nat.le_max_left _ _

/-- A cap-bounded path starting inside a set closed under all cap-admissible
successors ends inside the set. The state space itself may be infinite. -/
theorem bounded_path_stays_inside {State : Type} {moves : State → State → Prop}
    {count : State → Nat} {inside : State → Prop} {cap : Nat}
    (closed : ∀ {x y : State}, inside x → moves x y → count y ≤ cap → inside y)
    {s z : State} {k : Nat} (path : PeakPath moves count s z k) :
    k ≤ cap → inside s → inside z := by
  induction path with
  | done _ => exact fun _ hs => hs
  | step edge tail ih =>
    intro bounded hs
    have tailBound := Nat.le_trans (Nat.le_max_right _ _) bounded
    have nextInside := closed hs edge (Nat.le_trans (start_le_peak tail) tailBound)
    exact ih tailBound nextInside


structure Diagram where
  visits : List Int
  hands : List Int
  deriving DecidableEq

def crossings (d : Diagram) : Nat := d.hands.length

/-- Exact signed fields of 84.in, sha256 ab8c4de9773f93a8a0eac5dadefef25008ae90e1ebed4b2e05b644d2d0a8b986.
    Positive visits are over. The clockwise under-entry slot is hand + 2. -/
def d84 : Diagram := ⟨[1, 2, 3, 4, -5, 6, 7, -8, -9, 10, 11, -12, -13, 14, -4, -15, 16, -17, -18, 19, 8, -20, -21, 13, 22, -23, -2, -24, -25, 26, 17, -27, -6, 21, 28, -11, -29, 30, 23, -31, -14, 5, 32, -16, -33, 25, 34, -35, -10, 36, 20, -7, -37, 18, 38, -34, -39, -1, -30, 40, 12, -28, -36, 9, 41, -38, -26, 33, -42, -3, 31, -22, -40, 29, 35, -41, -19, 37, 27, -32, 15, 42, 24, 39, 43, 44, 45, 46, -47, 48, 49, -50, -51, 52, 53, -54, -55, 56, -46, -57, 58, -59, -60, 61, 50, -62, -63, 55, 64, -65, -44, -66, -67, 68, 59, -69, -48, 63, 70, -53, -71, 72, 65, -73, -56, 47, 74, -58, -75, 67, 76, -77, -52, 78, 62, -49, -79, 60, 80, -76, -81, -43, -72, 82, 54, -70, -78, 51, 83, -80, -68, 75, -84, -45, 73, -64, -82, 71, 77, -83, -61, 79, 69, -74, 57, 84, 66, 81], [1, -1, 1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, 1, -1, -1, 1, 1, -1, 1, -1, -1, 1, 1, 1, -1, -1, 1, 1, -1, -1, 1, -1, -1, 1, 1, -1, -1, 1, -1, -1, 1, -1, 1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, 1, -1, -1, 1, 1, -1, 1, -1, -1, 1, 1, 1, -1, -1, 1, 1, -1, -1, 1, -1, -1, 1, 1, -1, -1, 1, -1, -1]⟩


structure Model where
  move : Diagram → Diagram → Prop
  birth : Diagram → Diagram → Prop
  lower : Diagram → Diagram → Prop
  third : Diagram → Diagram → Prop
  casesOf : ∀ x y, move x y → birth x y ∨ lower x y ∨ third x y
  rises : ∀ x y, birth x y → crossings x < crossings y
  undo : ∀ x y, lower x y → birth y x

/-- A streamed diagram has a kept parent, so the parent's birth loop
    visits it even if a III step reached it from a different parent. -/
def Streamed (m : Model) (keep : Diagram → Prop) (x : Diagram) : Prop :=
  crossings x = 87 ∧ ∃ a, keep a ∧ m.birth a x

def Inside (m : Model) (keep : Diagram → Prop) (x : Diagram) : Prop :=
  keep x ∨ Streamed m keep x

/-- Every downward move is checked. For a reducible top result of III,
    the program may exhibit just one reduction into a kept state. -/
def Examined (m : Model) (keep : Diagram → Prop) (x : Diagram) : Prop :=
  (∀ y, m.lower x y → keep y) ∧
  (∀ y, m.third x y → keep y ∨
    (crossings y = 87 ∧ ∃ a, m.lower y a ∧ keep a))

/-- These are external obligations about all raw orbits and all directed
    disks, not consequences of a queue size, a tree or a printed total. -/
structure Audit (m : Model) (keep : Diagram → Prop) : Prop where
  start : keep d84
  floor : ∀ x, keep x → 84 ≤ crossings x
  short : ∀ x y, keep x → m.birth x y → crossings y < 87 → keep y
  stored : ∀ x, keep x → Examined m keep x
  top : ∀ x y, keep x → m.birth x y → crossings y = 87 → Examined m keep y

theorem fold_top {m : Model} {keep : Diagram → Prop} {y : Diagram}
    (top : crossings y = 87) (a : Diagram) (red : m.lower y a)
    (parent : keep a) : Inside m keep y :=
  Or.inr ⟨top, a, parent, m.undo y a red⟩

theorem streamed_closure (m : Model) (keep : Diagram → Prop) (audit : Audit m keep)
    {x y : Diagram} (inside : Inside m keep x) (step : m.move x y)
    (cap : crossings y ≤ 87) : Inside m keep y := by
  have done : Examined m keep x := by
    rcases inside with stored | ⟨height, a, ha, up⟩
    · exact audit.stored x stored
    · exact audit.top a x ha up height
  rcases m.casesOf x y step with up | down | third
  · have parent : keep x := by
      rcases inside with yes | extra
      · exact yes
      · have less := Nat.lt_of_lt_of_le (m.rises x y up) cap
        exact False.elim ((Nat.ne_of_lt less) extra.1)
    rcases Nat.lt_or_eq_of_le cap with below | top
    · exact Or.inl (audit.short x y parent up below)
    · exact Or.inr ⟨top, x, parent, up⟩
  · exact Or.inl (done.1 y down)
  · rcases done.2 y third with kept | ⟨height, a, red, ha⟩
    · exact Or.inl kept
    · exact fold_top (m := m) (keep := keep) (y := y) height a red ha

theorem raw_first_drop (m : Model) (keep : Diagram → Prop) (audit : Audit m keep)
    {z : Diagram} {peak : Nat} (path : PeakPath m.move crossings d84 z peak)
    (below : crossings z ≤ 83) : 88 ≤ peak := by
  by_cases cap : peak ≤ 87
  · have last := bounded_path_stays_inside
      (moves := m.move) (count := crossings) (cap := 87)
      (inside := Inside m keep) (s := d84) (z := z) (k := peak)
      (fun {x y} hx hxy hy => streamed_closure m keep audit (x := x) (y := y) hx hxy hy)
      path cap (Or.inl audit.start)
    have rank : 84 ≤ crossings z := by
      rcases last with stored | extra
      · exact audit.floor z stored
      · exact Nat.le_trans (by decide : 84 ≤ 87) (Nat.le_of_eq extra.1.symm)
    exact False.elim ((by decide : ¬ (84 : Nat) ≤ 83) (Nat.le_trans rank below))
  · exact Nat.lt_of_not_ge cap

end H7.Raw

/- KT-H7-R43 v0.3.1-L3b. The complete L2 file above is verbatim.
   The local face calculation and word operations below are new.
   Geometry and the exhaustive traversal are separate obligations. -/
namespace H7.Raw.Local

set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

structure Visit where
  name : Nat
  over : Bool
  hand : Bool
  deriving DecidableEq

abbrev Word := List Visit

/-- Decoder on valid input. The endpoint guard below is responsible for
    pair validity, sign validity and sphericity. -/
def decode (d : Diagram) : Word :=
  d.visits.map fun v =>
    ⟨v.natAbs, decide (v > 0), decide ((d.hands[v.natAbs-1]?.getD 0) > 0)⟩

def renamed (f : Nat → Nat) (v : Visit) : Visit := { v with name := f v.name }

/-- Oriented, signed, decorated cyclic word. No mirror or reversal rule.
    A renaming must be one-to-one on the entire support. -/
inductive Orbit : Word → Word → Prop where
  | refl (w) : Orbit w w
  | sym {a b} (h : Orbit a b) : Orbit b a
  | chain {a b c} (h : Orbit a b) (k : Orbit b c) : Orbit a c
  | cut (a b : Word) : Orbit (a ++ b) (b ++ a)
  | relabel (w : Word) (f : Nat → Nat)
      (inj : ∀ u ∈ w, ∀ v ∈ w, f u.name = f v.name → u.name = v.name) :
      Orbit w (w.map (renamed f))

theorem orbit_length {a b : Word} (e : Orbit a b) : a.length = b.length := by
  induction e with
  | refl => rfl
  | sym _ ih => exact ih.symm
  | chain _ _ ih jk => exact ih.trans jk
  | cut => simp [Nat.add_comm]
  | relabel => simp

def View (d : Diagram) (w : Word) : Prop :=
  Orbit (decode d) w ∧ w.length = 2 * crossings d

def Bounded (w : Word) (n : Nat) : Prop := ∀ v ∈ w, v.name ≤ n

def Base (d : Diagram) (w : Word) : Prop := View d w ∧ Bounded w (crossings d)

theorem transport {x y : Diagram} {w : Word}
    (eqv : Orbit (decode x) (decode y)) (size : crossings x = crossings y)
    (h : View x w) : View y w := by
  exact ⟨.chain (.sym eqv) h.1, h.2.trans (congrArg (2 * ·) size)⟩

/-- true is travel in traversal direction. At the incoming visit of sign
    p the mate's outgoing direction is -q*p*h in the ±1 convention. -/
def turn (q p h : Bool) : Bool := if p == h then !q else q

def Monogon (p h : Bool) : Prop :=
  turn true (!p) h = true ∨ turn false p h = false

/-- First edge x→y with heights p,p and hands h,k. On its mate edge
    r=true means y→x. Test both orientations of the first side. -/
def Forward (p h k r : Bool) : Prop :=
  turn true p k = r ∧ turn r (!p) h = true

instance (p h k r : Bool) : Decidable (Forward p h k r) := by
  unfold Forward
  infer_instance

def Digon (p h k r : Bool) : Prop :=
  Forward p h k r ∨
  (turn false p h = (!r) ∧ turn (!r) (!p) k = false)

instance (p h k r : Bool) : Decidable (Digon p h k r) := by
  unfold Digon
  infer_instance

theorem mono_turn (p h : Bool) : Monogon p h := by
  unfold Monogon
  cases p <;> cases h <;> decide

theorem two_turns (p h k r : Bool) :
    Digon p h k r ↔ k = (!h) := by
  cases p <;> cases h <;> cases k <;> cases r <;> decide

theorem forward_iff (p h k r : Bool) :
    Forward p h k r ↔ k = (!h) ∧ r = (p == h) := by
  cases p <;> cases h <;> cases k <;> cases r <;> decide

/-- Deletion removes one name if x=y and both names otherwise.
    Surviving names move down once per strictly smaller erased name. -/
def survives (x y : Nat) (v : Visit) : Bool :=
  decide (v.name ≠ x ∧ v.name ≠ y)

def rank (x y k : Nat) : Nat :=
  k - (if x < k then 1 else 0) - (if x ≠ y ∧ y < k then 1 else 0)

def erase (x y : Nat) (w : Word) : Word :=
  (w.filter (survives x y)).map (renamed (rank x y))

def Clear (x y : Nat) (w : Word) : Prop := w.all (survives x y) = true

/-- The actual reindexing from the original high diagram to the rebuilt one. -/
def restore (x y n k : Nat) : Nat :=
  if k = x then n+1 else if k = y then n+2 else rank x y k

theorem rank_injective {x y a b : Nat} (ax : a ≠ x) (ay : a ≠ y)
    (bx : b ≠ x) (by' : b ≠ y) (eq : rank x y a = rank x y b) : a = b := by
  unfold rank at eq
  split at eq <;> split at eq <;> split at eq <;> split at eq <;> omega

theorem reindex {w : Word} {x y n : Nat} (small : Bounded (erase x y w) n) :
    Orbit w (w.map (renamed (restore x y n))) := by
  have bound : ∀ v ∈ w, v.name ≠ x → v.name ≠ y → rank x y v.name ≤ n := by
    intro v hv ax ay
    have hv' : v ∈ w.filter (survives x y) :=
      List.mem_filter.mpr ⟨hv, by simp [survives, ax, ay]⟩
    exact small (renamed (rank x y) v) (List.mem_map.mpr ⟨v, hv', rfl⟩)
  apply Orbit.relabel
  intro u hu v hv eq
  by_cases ux : u.name = x
  · by_cases vx : v.name = x
    · exact ux.trans vx.symm
    by_cases vy : v.name = y
    · simp only [restore, ite_eq_left ux, ite_eq_right vx, ite_eq_left vy] at eq
      omega
    have hv' := bound v hv vx vy
    simp only [restore, ite_eq_left ux, ite_eq_right vx, ite_eq_right vy] at eq
    omega
  by_cases uy : u.name = y
  · by_cases vx : v.name = x
    · simp only [restore, ite_eq_right ux, ite_eq_left uy, ite_eq_left vx] at eq
      omega
    by_cases vy : v.name = y
    · exact uy.trans vy.symm
    have hv' := bound v hv vx vy
    simp only [restore, ite_eq_right ux, ite_eq_left uy, ite_eq_right vx, ite_eq_right vy] at eq
    omega
  have hu' := bound u hu ux uy
  by_cases vx : v.name = x
  · simp only [restore, ite_eq_right ux, ite_eq_right uy, ite_eq_left vx] at eq
    omega
  by_cases vy : v.name = y
  · simp only [restore, ite_eq_right ux, ite_eq_right uy, ite_eq_right vx, ite_eq_left vy] at eq
    omega
  simp only [restore, ite_eq_right ux, ite_eq_right uy, ite_eq_right vx, ite_eq_right vy] at eq
  exact rank_injective ux uy vx vy eq

theorem untouched {w : Word} {x y : Nat} (hc : Clear x y w) (n : Nat) :
    w.map (renamed (restore x y n)) = erase x y w := by
  have keep := List.all_eq_true.mp hc
  unfold erase
  rw [List.filter_eq_self.mpr keep]
  apply List.map_congr_left
  intro v hv
  have ne : v.name ≠ x ∧ v.name ≠ y := of_decide_eq_true (keep v hv)
  simp [renamed, restore, ne.1, ne.2]

def loopPair (x : Nat) (p h : Bool) : Word :=
  [⟨x,p,h⟩, ⟨x,!p,h⟩]

def pair (x y : Nat) (p h k : Bool) : Word :=
  [⟨x,p,h⟩, ⟨y,p,k⟩]

def mates (x y : Nat) (p h k r : Bool) : Word :=
  if r then pair y x (!p) k h else pair x y (!p) h k

/-- Gap zero is also available on the crossing-free circle. Other gaps
    precede actual visits. The second gap is measured from the first. -/
def Gap (i : Nat) (w : Word) : Prop := i = 0 ∨ i < w.length

def addI (w : Word) (n i : Nat) (p h : Bool) : Word :=
  w.take i ++ loopPair (n+1) p h ++ w.drop i

def addII (w : Word) (n i g : Nat) (p h r : Bool) : Word :=
  w.take i ++ pair (n+1) (n+2) p h (!h) ++ (w.drop i).take g ++
    mates (n+1) (n+2) p h (!h) r ++ (w.drop i).drop g

inductive Up : Diagram → Diagram → Prop where
  | one {lo hi w i p h} (src : Base lo w) (site : Gap i w)
      (dst : View hi (addI w (crossings lo) i p h)) : Up lo hi
  | two {lo hi w i g p h r} (src : Base lo w) (site : Gap (i+g) w)
      (dst : View hi (addII w (crossings lo) i g p h r)) : Up lo hi

/-- Downward detection uses directed face turns and deletion by filtering,
    never an Up witness. Pick a cyclic cut ending on a surviving visit
    whenever one exists. Empty b in the II case allows the same gap. -/
inductive Down : Diagram → Diagram → Prop where
  | one {hi lo a b x p h}
      (site : b ≠ [] ∨ a = [])
      (ca : Clear x x a) (cb : Clear x x b)
      (src : View hi (a ++ loopPair x p h ++ b))
      (dst : Base lo (erase x x (a ++ loopPair x p h ++ b))) : Down hi lo
  | two {hi lo a b c x y p h k r}
      (diff : x ≠ y) (site : c ≠ [] ∨ (a = [] ∧ b = []))
      (disk : Digon p h k r)
      (ca : Clear x y a) (cb : Clear x y b) (cc : Clear x y c)
      (src : View hi (a ++ pair x y p h k ++ b ++ mates x y p h k r ++ c))
      (dst : Base lo (erase x y (a ++ pair x y p h k ++ b ++ mates x y p h k r ++ c))) :
      Down hi lo

theorem addI_length (w : Word) (n i : Nat) (p h : Bool) :
    (addI w n i p h).length = w.length + 2 := by
  simp only [addI, List.length_append, List.length_take, List.length_drop,
    show (loopPair (n+1) p h).length = 2 from rfl]
  omega

theorem addII_length (w : Word) (n i g : Nat) (p h r : Bool) :
    (addII w n i g p h r).length = w.length + 4 := by
  have m : (mates (n+1) (n+2) p h (!h) r).length = 2 := by
    cases r <;> rfl
  simp only [addII, List.length_append, List.length_take, List.length_drop, m,
    show (pair (n+1) (n+2) p h (!h)).length = 2 from rfl]
  omega

theorem up_size {lo hi : Diagram} (e : Up lo hi) :
    crossings hi = crossings lo + 1 ∨ crossings hi = crossings lo + 2 := by
  cases e with
  | one src _ dst =>
    have s := src.1.2
    have t := dst.2
    rw [addI_length] at t
    left
    omega
  | two src _ dst =>
    have s := src.1.2
    have t := dst.2
    rw [addII_length] at t
    right
    omega

theorem erase_one (a b : Word) (x : Nat) (p h : Bool) :
    erase x x (a ++ loopPair x p h ++ b) = erase x x a ++ erase x x b := by
  simp [erase, loopPair, survives]

theorem erase_two (a b c : Word) (x y : Nat) (p h k r : Bool) :
    erase x y (a ++ pair x y p h k ++ b ++ mates x y p h k r ++ c) =
      erase x y a ++ (erase x y b ++ erase x y c) := by
  cases r <;> simp [erase, mates, pair, survives]

theorem keep_length {x y : Nat} {a : Word} (ha : Clear x y a) :
    (erase x y a).length = a.length := by
  rw [← untouched ha 0, List.length_map]

theorem new_view {hi lo : Diagram} {w : Word} {x y : Nat}
    (src : View hi w) (dst : Base lo (erase x y w)) :
    View hi (w.map (renamed (restore x y (crossings lo)))) :=
  by
    refine ⟨.chain src.1 (reindex dst.2), ?_⟩
    rw [List.length_map]
    exact src.2

theorem restored_loop (x n : Nat) (p h : Bool) :
    (loopPair x p h).map (renamed (restore x x n)) = loopPair (n+1) p h := by
  simp [loopPair, renamed, restore]

theorem restored_pair {x y : Nat} (diff : x ≠ y) (n : Nat) (p h k : Bool) :
    (pair x y p h k).map (renamed (restore x y n)) = pair (n+1) (n+2) p h k := by
  simp [pair, renamed, restore, Ne.symm diff]

theorem restored_mates {x y : Nat} (diff : x ≠ y) (n : Nat) (p h k r : Bool) :
    (mates x y p h k r).map (renamed (restore x y n)) = mates (n+1) (n+2) p h k r := by
  cases r <;> simp [mates, pair, renamed, restore, Ne.symm diff]

theorem gap_of_cut (a b : Word) (site : b ≠ [] ∨ a = []) :
    Gap a.length (a ++ b) := by
  rcases site with hb | ha
  · right
    have pos : 0 < b.length := by
      cases b with
      | nil => exact False.elim (hb rfl)
      | cons _ _ => exact Nat.succ_pos _
    rw [List.length_append]
    omega
  · left
    rw [ha]
    rfl

theorem gap_of_two_cuts (a b c : Word) (site : c ≠ [] ∨ (a = [] ∧ b = [])) :
    Gap (a.length + b.length) (a ++ (b ++ c)) := by
  rcases site with hc | ⟨ha,hb⟩
  · right
    have pos : 0 < c.length := by
      cases c with
      | nil => exact False.elim (hc rfl)
      | cons _ _ => exact Nat.succ_pos _
    simp only [List.length_append]
    omega
  · left
    rw [ha, hb]
    rfl

theorem first_cut (a b : Word) (n : Nat) (p h : Bool) :
    addI (a ++ b) n a.length p h = a ++ loopPair (n+1) p h ++ b := by
  simp [addI]

theorem both_cuts (a b c : Word) (n : Nat) (p h r : Bool) :
    addII (a ++ (b ++ c)) n a.length b.length p h r =
    a ++ pair (n+1) (n+2) p h (!h) ++ b ++ mates (n+1) (n+2) p h (!h) r ++ c := by
  simp [addII]

theorem undo_one {hi lo a b x p h}
      (site : b ≠ [] ∨ a = [])
      (ca : Clear x x a) (cb : Clear x x b)
      (src : View hi (a ++ loopPair x p h ++ b))
      (dst : Base lo (erase x x (a ++ loopPair x p h ++ b))) : Up lo hi := by
    have high := new_view src dst
    rw [erase_one] at dst
    rw [List.map_append, List.map_append, untouched ca, restored_loop, untouched cb] at high
    have gap : Gap (erase x x a).length (erase x x a ++ erase x x b) := by
      unfold Gap
      rw [List.length_append, keep_length ca, keep_length cb, ← List.length_append]
      exact gap_of_cut a b site
    refine Up.one (p := p) (h := h) dst gap ?_
    rw [first_cut]
    exact high

theorem undo_two {hi lo a b c x y p h k r}
      (diff : x ≠ y) (site : c ≠ [] ∨ (a = [] ∧ b = []))
      (disk : Digon p h k r)
      (ca : Clear x y a) (cb : Clear x y b) (cc : Clear x y c)
      (src : View hi (a ++ pair x y p h k ++ b ++ mates x y p h k r ++ c))
      (dst : Base lo (erase x y (a ++ pair x y p h k ++ b ++ mates x y p h k r ++ c))) :
      Up lo hi := by
    have hk := (two_turns p h k r).mp disk
    subst k
    have high := new_view src dst
    rw [erase_two] at dst
    simp only [List.map_append, untouched ca, untouched cb, untouched cc,
      restored_pair diff, restored_mates diff] at high
    have gap : Gap ((erase x y a).length + (erase x y b).length)
        (erase x y a ++ (erase x y b ++ erase x y c)) := by
      unfold Gap
      simp only [List.length_append, keep_length ca, keep_length cb, keep_length cc]
      have orig := gap_of_two_cuts a b c site
      simp only [Gap, List.length_append] at orig
      exact orig
    refine Up.two (i := (erase x y a).length) (g := (erase x y b).length)
      (p := p) (h := h) (r := r) dst gap ?_
    rw [both_cuts]
    exact high

/-- No inverse axiom. The recovered gap counts the surviving prefix.
    The two inserted names are in traversal order, not numerical order
    of the old names. The two orders of the return segment are covered. -/
theorem undo {hi lo : Diagram} (e : Down hi lo) : Up lo hi := by
  cases e with
  | one site ca cb src dst => exact undo_one site ca cb src dst
  | two diff site disk ca cb cc src dst => exact undo_two diff site disk ca cb cc src dst

/-- ok only restricts endpoints. No invariant, undo, cost, or
    closure property of ok or tri is assumed. -/
def model (ok : Diagram → Prop) (tri : Diagram → Diagram → Prop) : Model where
  birth := fun x y => ok x ∧ ok y ∧ Up x y
  lower := fun x y => ok x ∧ ok y ∧ Down x y
  third := tri
  move := fun x y =>
    (ok x ∧ ok y ∧ Up x y) ∨ (ok x ∧ ok y ∧ Down x y) ∨ tri x y
  casesOf := fun _ _ e => e
  rises := by
    intro x y e
    have size := up_size e.2.2
    omega
  undo := fun _ _ e => ⟨e.2.1, e.1, undo e.2.2⟩

theorem local_first_drop (ok : Diagram → Prop) (tri : Diagram → Diagram → Prop)
    (keep : Diagram → Prop) (audit : Audit (model ok tri) keep)
    {z : Diagram} {peak : Nat} (path : PeakPath (model ok tri).move crossings d84 z peak)
    (below : crossings z ≤ 83) : 88 ≤ peak :=
  raw_first_drop (model ok tri) keep audit path below

def Same (x y : Diagram) : Prop :=
  Orbit (decode x) (decode y) ∧ crossings x = crossings y

theorem carry {x y : Diagram} {w : Word} (e : Same x y) (h : Base x w) :
    Base y w := by
  refine ⟨transport e.1 e.2 h.1, ?_⟩
  rw [← e.2]
  exact h.2

theorem up_orbit {x y a b : Diagram} (ex : Same x a) (ey : Same y b)
    (step : Up x y) : Up a b := by
  cases step with
  | one src site dst =>
    have next := transport ey.1 ey.2 dst
    rw [ex.2] at next
    exact Up.one (carry ex src) site next
  | two src site dst =>
    have next := transport ey.1 ey.2 dst
    rw [ex.2] at next
    exact Up.two (carry ex src) site next

theorem down_orbit {x y a b : Diagram} (ex : Same x a) (ey : Same y b)
    (step : Down x y) : Down a b := by
  cases step with
  | one site ca cb src dst =>
    exact Down.one site ca cb (transport ex.1 ex.2 src) (carry ey dst)
  | two diff site disk ca cb cc src dst =>
    exact Down.two diff site disk ca cb cc (transport ex.1 ex.2 src) (carry ey dst)

/- Pinned F1 witness. Zero-based AFTER indices 28,45 and 47 give
   the raw BEFORE indices 29,46 and 48. The upper edge is first.
   Order +1 is parallel, i.e. r=false. Clockwise slot 3 is hand +1.
   This disk closes on the backward side of its first edge. -/
def d86 : Diagram :=
  ⟨d84.visits.take 29 ++ [85,86] ++ (d84.visits.drop 29).take 17 ++
    [-85,-86] ++ d84.visits.drop 46, d84.hands ++ [1,-1]⟩

def d87 : Diagram :=
  ⟨d86.visits.take 48 ++ [87,-87] ++ d86.visits.drop 48, d86.hands ++ [1]⟩

theorem literal {d : Diagram} {w : Word} (e : decode d = w)
    (len : w.length = 2 * crossings d) : View d w := by
  refine ⟨?_, len⟩
  rw [e]
  exact .refl _

theorem literal_base {d : Diagram} {w : Word} (e : decode d = w)
    (len : w.length = 2 * crossings d)
    (bound : w.all (fun v => decide (v.name ≤ crossings d)) = true) : Base d w := by
  refine ⟨literal e len, ?_⟩
  intro v hv
  exact of_decide_eq_true (List.all_eq_true.mp bound v hv)

/-- A deletion across the cut. Label 1 is erased, 2 becomes 1.
    Inverting at gap zero must give the deleted crossing label 2. -/
theorem seam :
    Up ⟨[1,-1],[1]⟩ ⟨[-1,2,-2,1],[1,1]⟩ := by
  apply undo
  refine Down.one (a := []) (b := loopPair 2 true true) (x := 1)
    (p := true) (h := true) (.inr rfl) rfl rfl ?_ ?_
  · exact ⟨Orbit.cut [⟨1,false,true⟩,⟨2,true,true⟩,⟨2,false,true⟩]
      [⟨1,true,true⟩], rfl⟩
  · exact literal_base rfl rfl rfl

theorem reject_bad_moves :
    ¬Digon true true true false ∧ ¬Forward true true false false ∧ ¬Up d84 d84 := by
  refine ⟨by decide, by decide, ?_⟩
  intro e
  have size := up_size e
  omega

theorem drop86 : Down d86 d84 := by
  refine Down.two (x := 85) (y := 86) (p := true) (h := true) (k := false)
    (r := false) (a := (decode d84).take 29) (b := ((decode d84).drop 29).take 17)
    (c := (decode d84).drop 46) (by decide) (.inl (by decide)) (by decide)
    (by rfl) (by rfl) (by rfl) ?_ ?_
  · exact literal rfl rfl
  · exact literal_base rfl rfl rfl

theorem drop87 : Down d87 d86 := by
  refine Down.one (x := 87) (p := true) (h := true)
    (a := (decode d86).take 48) (b := (decode d86).drop 48)
    (.inl (by decide)) (by rfl) (by rfl) ?_ ?_
  · exact literal rfl rfl
  · exact literal_base rfl rfl rfl

theorem actual_prefix :
    Up d84 d86 ∧ Up d86 d87 ∧ crossings d84 = 84 ∧
    crossings d86 = 86 ∧ crossings d87 = 87 :=
  ⟨undo drop86, undo drop87, rfl, rfl, rfl⟩

/-- The L2 top-layer folding rule applied to the exact last diagram of
    the example. The endpoint guard and membership of d86 are explicit. -/
theorem actual_fold {ok : Diagram → Prop} {tri : Diagram → Diagram → Prop}
    {keep : Diagram → Prop} (v : ok d86) (w : ok d87) (mem : keep d86) :
    Inside (model ok tri) keep d87 :=
  fold_top (m := model ok tri) (keep := keep) (y := d87)
    rfl d86 ⟨w, v, drop87⟩ mem

end H7.Raw.Local

/-!
# Kamui Knot-Lean Kernel v0.1.0 — sphere face-table checker

The input is one oriented cyclic traversal and one rotation bit per label.
The caller supplies a face table; both cyclic origins and face order are free.
The empty traversal with zero labels represents the single crossingless circle
and uses the empty dart table (its two complementary disks have no darts).
The code below operates before canonicalization. Its theorem concerns finite
incidence data. It does not prove a realization or isotopy theorem for knots.
-/

namespace KamuiKnot.Sphere

structure Visit where
  label : Nat
  over : Bool

structure Diagram where
  visits : List Visit
  cw : List Bool

abbrev FaceTable := List (List Nat)

private def lookup {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, i+1 => lookup xs i

private def visitMatches (label : Nat) (over : Bool) (v : Visit) : Bool :=
  (v.label == label) && (v.over == over)

private def occurrences {α : Type} (test : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (if test x then 1 else 0) + occurrences test xs

private def findVisit (label : Nat) (over : Bool) : List Visit → Nat → Option Nat
  | [], _ => none
  | v :: vs, pos =>
    if visitMatches label over v then some pos else findVisit label over vs (pos + 1)

private def rotate (a b c d p : Nat) : Option Nat :=
  if p = a then some b else
  if p = b then some c else
  if p = c then some d else
  if p = d then some a else none

/-- Cross the traversal edge, then rotate clockwise once at its endpoint.
Visit i has incoming dart 2i and outgoing dart 2i+1. -/
def faceNext (g : Diagram) (p : Nat) : Option Nat := do
  let width := 2 * g.visits.length
  if p ≥ width then
    none
  else
    let mate := if p % 2 = 1 then (p + 1) % width else (p + width - 1) % width
    let v ← lookup g.visits (mate / 2)
    let bit ← lookup g.cw (v.label - 1)
    let overPos ← findVisit v.label true g.visits 0
    let underPos ← findVisit v.label false g.visits 0
    let oi := 2 * overPos
    let ui := 2 * underPos
    if bit then rotate oi ui (oi + 1) (ui + 1) mate
    else rotate oi (ui + 1) (oi + 1) ui mate

/-- Check the final edge back to the first dart as well as interior edges. -/
def checkWalk (successor : Nat → Option Nat) (origin curr : Nat) : List Nat → Bool
  | [] => if successor curr = some origin then true else false
  | t :: rest =>
    if successor curr = some t then checkWalk successor origin t rest else false

def checkFaces (successor : Nat → Option Nat) : FaceTable → Bool
  | [] => true
  | [] :: _ => false
  | (origin :: more) :: rest =>
    if checkWalk successor origin origin more then checkFaces successor rest else false

/-- Check the number of visits, label incidences, dart partition, and Euler
face count. The length equalities together with the multiplicity checks
exclude additional labels or darts outside the indicated ranges. -/
def incidenceOK (g : Diagram) (faces : FaceTable) : Bool :=
  let n := g.cw.length
  if n = 0 then g.visits.isEmpty && faces.isEmpty
  else
    let darts : List Nat := faces.foldr (fun face acc => face ++ acc) []
    let labelsOK := (List.range n).all (fun i =>
      (occurrences (visitMatches (i + 1) true) g.visits == 1) &&
      (occurrences (visitMatches (i + 1) false) g.visits == 1))
    let dartsOK := (List.range (4 * n)).all (fun p =>
      occurrences (fun q => q == p) darts == 1)
    (g.visits.length == 2 * n) && labelsOK && (faces.length == n + 2) &&
      (darts.length == 4 * n) && dartsOK

def check (g : Diagram) (faces : FaceTable) : Bool :=
  if incidenceOK g faces then checkFaces (faceNext g) faces else false

/-- Independent declarative description of a walk ending with a closing
edge from the last listed dart to its first dart. -/
inductive Closes (successor : Nat → Option Nat) (origin : Nat) :
    Nat → List Nat → Prop where
  | last {curr : Nat} (back : successor curr = some origin) : Closes successor origin curr []
  | step {curr t : Nat} {rest : List Nat} (link : successor curr = some t)
      (tail : Closes successor origin t rest) : Closes successor origin curr (t :: rest)

inductive FaceCycles (successor : Nat → Option Nat) : FaceTable → Prop where
  | empty : FaceCycles successor []
  | add {origin : Nat} {more : List Nat} {rest : FaceTable}
      (cycle : Closes successor origin origin more) (others : FaceCycles successor rest) :
      FaceCycles successor ((origin :: more) :: rest)

theorem walk_sound (successor : Nat → Option Nat) (origin : Nat) (rest : List Nat) :
    ∀ curr, checkWalk successor origin curr rest = true → Closes successor origin curr rest := by
  induction rest with
  | nil =>
    intro curr h
    by_cases back : successor curr = some origin
    · exact Closes.last back
    · simp [checkWalk, back] at h
  | cons t rest ih =>
    intro curr h
    by_cases edge : successor curr = some t
    · exact Closes.step edge (ih t (by simpa [checkWalk, edge] using h))
    · simp [checkWalk, edge] at h

theorem faces_sound (successor : Nat → Option Nat) (faces : FaceTable) :
    checkFaces successor faces = true → FaceCycles successor faces := by
  induction faces with
  | nil =>
    intro _
    exact FaceCycles.empty
  | cons face rest ih =>
    cases face with
    | nil =>
      intro h
      simp [checkFaces] at h
    | cons origin more =>
      intro h
      cases walkOk : checkWalk successor origin origin more with
      | false => simp [checkFaces, walkOk] at h
      | true =>
        exact FaceCycles.add (walk_sound successor origin more origin walkOk)
          (ih (by simpa [checkFaces, walkOk] using h))

/-- Every accepted table satisfies the executable incidence checks. Each
face is nonempty and its consecutive darts, including the last-to-first
pair, follow the declared clockwise-after-edge successor. -/
theorem check_sound (g : Diagram) (faces : FaceTable) (h : check g faces = true) :
    incidenceOK g faces = true ∧ FaceCycles (faceNext g) faces := by
  by_cases counts : incidenceOK g faces = true
  · exact ⟨counts, faces_sound (faceNext g) faces (by simpa [check, counts] using h)⟩
  · simp [check, counts] at h

def circle : Diagram := ⟨[], []⟩
def kink : Diagram := ⟨[⟨1, true⟩, ⟨1, false⟩], [true]⟩

theorem circle_accepts : check circle [] = true := rfl
theorem kink_accepts : check kink [[0], [1], [2, 3]] = true := rfl
theorem wrong_cycle_rejects : check kink [[0], [2], [1, 3]] = false := rfl

end KamuiKnot.Sphere

namespace KT84.Surface
open H7.Raw


def diagram (d : Diagram) : KamuiKnot.Sphere.Diagram :=
  ⟨d.visits.map (fun v => ⟨v.natAbs, decide (0 < v)⟩),
   d.hands.map (fun h => decide (h < 0))⟩

def validSigns (d : Diagram) : Bool :=
  d.hands.all (fun h => decide (h = 1 ∨ h = -1))

def Valid (d : Diagram) : Prop :=
  validSigns d = true ∧ ∃ table, KamuiKnot.Sphere.check (diagram d) table = true

def faces84 : KamuiKnot.Sphere.FaceTable := [[0, 281, 168, 113], [1, 52, 76, 116], [2, 114, 166, 54], [3, 139, 78, 51], [4, 53, 164, 137], [5, 28, 80, 140], [6, 138, 162, 30], [7, 82, 27], [8, 29, 160, 84], [9, 65, 45, 25, 81], [10, 83, 158, 63], [11, 102, 43, 66], [12, 64, 156, 104], [13, 41, 101], [14, 103, 154, 39], [15, 126, 99, 42], [16, 40, 152, 128], [17, 97, 125], [18, 127, 150, 95], [19, 70, 123, 98], [20, 96, 148, 72], [21, 121, 69], [22, 71, 146, 119], [23, 46, 67, 122], [24, 120, 144, 48], [26, 47, 142, 79], [31, 86, 159], [32, 161, 136, 88], [33, 61, 157, 85], [34, 87, 134, 59], [35, 106, 155, 62], [36, 60, 132, 108], [37, 153, 105], [38, 107, 130, 151], [44, 100, 124, 68], [49, 77, 141], [50, 143, 118, 75], [55, 90, 135, 163], [56, 165, 112, 92], [57, 133, 89], [58, 91, 110, 131], [73, 117, 145], [74, 147, 94, 111, 167, 283, 242, 315, 262, 279, 335, 115], [93, 149, 129, 109], [169, 220, 244, 284], [170, 282, 334, 222], [171, 307, 246, 219], [172, 221, 332, 305], [173, 196, 248, 308], [174, 306, 330, 198], [175, 250, 195], [176, 197, 328, 252], [177, 233, 213, 193, 249], [178, 251, 326, 231], [179, 270, 211, 234], [180, 232, 324, 272], [181, 209, 269], [182, 271, 322, 207], [183, 294, 267, 210], [184, 208, 320, 296], [185, 265, 293], [186, 295, 318, 263], [187, 238, 291, 266], [188, 264, 316, 240], [189, 289, 237], [190, 239, 314, 287], [191, 214, 235, 290], [192, 288, 312, 216], [194, 215, 310, 247], [199, 254, 327], [200, 329, 304, 256], [201, 229, 325, 253], [202, 255, 302, 227], [203, 274, 323, 230], [204, 228, 300, 276], [205, 321, 273], [206, 275, 298, 319], [212, 268, 292, 236], [217, 245, 309], [218, 311, 286, 243], [223, 258, 303, 331], [224, 333, 280, 260], [225, 301, 257], [226, 259, 278, 299], [241, 285, 313], [261, 317, 297, 277]]

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem d84_check : KamuiKnot.Sphere.check (diagram d84) faces84 = true := by decide +kernel
theorem valid_start : Valid d84 := ⟨rfl, faces84, d84_check⟩
theorem face_partition :
    KamuiKnot.Sphere.incidenceOK (diagram d84) faces84 = true ∧
      KamuiKnot.Sphere.FaceCycles (KamuiKnot.Sphere.faceNext (diagram d84)) faces84 :=
  KamuiKnot.Sphere.check_sound _ _ d84_check

theorem d84_counts :
    crossings d84 = 84 ∧ faces84.length = 86 ∧ faces84.flatten.length = 336 := by decide
theorem reject_missing_face : KamuiKnot.Sphere.check (diagram d84) faces84.tail = false := by decide +kernel

end KT84.Surface
namespace KT84
open H7.Raw

/-- A physical step can change the representative by a free isotopy, or
    induce a move. The relation and size are supplied by the geometry layer. -/
theorem lift_path {G : Type} {geo : G → G → Prop} {c : G → Nat}
    {m : Diagram → Diagram → Prop} {rep : G → Diagram → Prop}
    (count_eq : ∀ g x, rep g x → c g = crossings x)
    (one : ∀ g h x, geo g h → rep g x →
      ∃ y, rep h y ∧ (x = y ∨ m x y))
    {s t : G} {k : Nat} (path : PeakPath geo c s t k) :
    ∀ x, rep s x → ∃ y, rep t y ∧ PeakPath m crossings x y k := by
  induction path with
  | done s =>
    intro x hx
    refine ⟨x, hx, ?_⟩
    rw [count_eq s x hx]
    exact .done x
  | @step s u t j e tail ih =>
    intro x hx
    obtain ⟨y, hy, h⟩ := one s u x e hx
    obtain ⟨z, hz, p⟩ := ih y hy
    refine ⟨z, hz, ?_⟩
    rw [count_eq s x hx]
    rcases h with h | move
    · subst y
      change PeakPath m crossings x z (max (crossings x) j)
      rw [Nat.max_eq_right (start_le_peak p)]
      exact p
    · exact .step move p

theorem physical_first_drop {G : Type} {geo : G → G → Prop} {c : G → Nat}
    {rep : G → Diagram → Prop} {s t : G} {k : Nat}
    (model : Model) (keep : Diagram → Prop) (audit : Audit model keep)
    (count_eq : ∀ g x, rep g x → c g = crossings x)
    (one : ∀ g h x, geo g h → rep g x →
      ∃ y, rep h y ∧ (x = y ∨ model.move x y))
    (initial : rep s d84) (path : PeakPath geo c s t k) (small : c t ≤ 83) :
    88 ≤ k := by
  obtain ⟨y, hy, p⟩ := lift_path count_eq one path d84 initial
  exact raw_first_drop model keep audit p (count_eq t y hy ▸ small)

end KT84
namespace KT84.Kernel
open H7.Raw H7.Raw.Local KT84.Surface

/-- The cyclic edge that contains a departure dart in the port convention. -/
def edgeAt (len p : Nat) :=
  if p%2 = 1 then p/2 else (p/2+len-1)%len

def after (d : Diagram) (i : Nat) := (i+1)%d.visits.length
def get (d : Diagram) (i : Nat) := d.visits[i]?.getD 0

def height (d : Diagram) (i : Nat) : Nat :=
  (if get d i > 0 then 1 else 0) + (if get d (after d i) > 0 then 1 else 0)

def exch (d : Diagram) (a i : Nat) :=
  if i = a then after d a else if i = after d a then a else i

def flip3 (d : Diagram) (a b c : Nat) : Diagram :=
  ⟨(List.range d.visits.length).map (fun i => get d (exch d a (exch d b (exch d c i)))),
    d.hands⟩

/-- Verify the face cycle and its three distinct crossings, the six visits
    and the height order. All indices are zero-based. -/
def triangle (d : Diagram) (p q r : Nat) : Bool :=
  let f := KamuiKnot.Sphere.faceNext (diagram d)
  let n := d.visits.length
  let a := edgeAt n p
  let b := edgeAt n q
  let c := edgeAt n r
  let levels := [height d a, height d b, height d c]
  decide (f p = some q ∧ f q = some r ∧ f r = some p) &&
    decide ([p,q,r].Nodup ∧ [(get d (p/2)).natAbs,(get d (q/2)).natAbs,(get d (r/2)).natAbs].Nodup) &&
    decide ([a,after d a,b,after d b,c,after d c].Nodup) &&
    decide (0 ∈ levels ∧ 1 ∈ levels ∧ 2 ∈ levels)

def output (d : Diagram) (p q r : Nat) :=
  flip3 d (edgeAt d.visits.length p) (edgeAt d.visits.length q) (edgeAt d.visits.length r)

def directed (d e : Diagram) : Prop :=
  ∃ a p q r, Same d a ∧ triangle a p q r = true ∧ Same (output a p q r) e

def III (d e : Diagram) : Prop :=
  Valid d ∧ Valid e ∧ (directed d e ∨ directed e d)

theorem third_height {x y : Diagram} (h : directed x y) : crossings x = crossings y := by
  obtain ⟨a,p,q,r,s,_,t⟩ := h
  exact s.2.trans t.2

theorem third_cost {x y : Diagram} (h : III x y) : crossings x = crossings y := by
  rcases h.2.2 with e | e
  · exact third_height e
  · exact (third_height e).symm

theorem third_inverse {x y : Diagram} (h : III x y) : III y x :=
  ⟨h.2.1, h.1, h.2.2.elim Or.inr Or.inl⟩

def moves : Model := model Valid III

theorem same_refl (x : Diagram) : Same x x := ⟨.refl _,rfl⟩

/-- Only states represented by a row at or above the floor can be kept.
    Full closure checks must use this very set, including when deciding
    membership of the output of a downward move. -/
def Kept (rows : List Diagram) (x : Diagram) : Prop :=
  ∃ a ∈ d84 :: rows, 84 ≤ crossings a ∧ Same a x

theorem start (rows : List Diagram) : Kept rows d84 :=
  ⟨d84, by simp, by decide, same_refl _⟩

theorem floor {rows : List Diagram} {x : Diagram} (h : Kept rows x) : 84 ≤ crossings x := by
  obtain ⟨a,_,hc,e⟩ := h
  exact e.2 ▸ hc

/-- Three remaining computational obligations, evaluated against exactly
    this floor-filtered and orbit-saturated candidate. -/
structure Closure (rows : List Diagram) : Prop where
  short : ∀ x y, Kept rows x → moves.birth x y → crossings y < 87 → Kept rows y
  stored : ∀ x, Kept rows x → Examined moves (Kept rows) x
  top : ∀ x y, Kept rows x → moves.birth x y → crossings y = 87 → Examined moves (Kept rows) y

theorem audit {rows : List Diagram} (c : Closure rows) : Audit moves (Kept rows) :=
  ⟨start rows,fun _ h => floor h,c.short,c.stored,c.top⟩

theorem first_drop {G : Type} {geo : G → G → Prop} {count : G → Nat}
    {rep : G → Diagram → Prop} {s t : G} {k : Nat}
    {rows : List Diagram} (certificate : Closure rows)
    (count_eq : ∀ g x, rep g x → count g = crossings x)
    (one : ∀ g h x, geo g h → rep g x →
      ∃ y, rep h y ∧ (x = y ∨ moves.move x y))
    (hs : rep s d84) (p : PeakPath geo count s t k) (small : count t ≤ 83) : 88 ≤ k :=
  KT84.physical_first_drop moves (Kept rows) (audit certificate) count_eq one hs p small

/-- The raw03 tree row 1798 uses the edge across positions 173 and 0. -/
def seamHigh : Diagram :=
  let row1 := 85 :: (-85) :: d84.visits
  ⟨[-86,-87] ++ row1.take 86 ++ [87,86] ++ row1.drop 86, d84.hands ++ [1,1,-1]⟩
def landing := output seamHigh 0 293 180
theorem seam_triangle : directed seamHigh landing :=
  ⟨seamHigh,0,293,180,same_refl _,by decide +kernel,same_refl _⟩

theorem seam_output :
    [89,90,146,147,173,0].map (get landing) = [43,86,-43,-81,-86,81] ∧
    crossings landing = 87 := by decide +kernel

theorem wrong_face : triangle seamHigh 0 180 293 = false := by decide +kernel

end KT84.Kernel
namespace KT84.Equivalence
open H7.Raw H7.Raw.Local
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

/-- A certificate contains a cyclic offset and two name tables. Table
    position k-1 gives the image of the positive label k. The backward
    check prevents merging distinct source crossings. -/
structure Witness where
  cut : Nat
  forward : List Nat
  backward : List Nat

def lookup (table : List Nat) (k : Nat) : Nat := table[k-1]?.getD 0

def rotate (w : Word) (k : Nat) := w.drop k ++ w.take k

def compare (d e : Diagram) (s : Witness) : Bool :=
  let w := rotate (decode d) s.cut
  let f := lookup s.forward
  let g := lookup s.backward
  decide (crossings d = crossings e) &&
  decide (w.map (renamed f) = decode e) &&
  w.all (fun v => decide (g (f v.name) = v.name))

theorem compare_sound {d e : Diagram} {s : Witness} (h : compare d e s = true) : Same d e := by
  simp only [compare, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨cost, eq⟩,back⟩ := h
  refine ⟨?_,cost⟩
  have rot := Orbit.cut ((decode d).take s.cut) ((decode d).drop s.cut)
  rw [List.take_append_drop] at rot
  apply Orbit.chain rot
  rw [← eq]
  apply Orbit.relabel
  intro u hu v hv same
  have hu' := of_decide_eq_true (List.all_eq_true.mp back u hu)
  have hv' := of_decide_eq_true (List.all_eq_true.mp back v hv)
  exact hu'.symm.trans ((congrArg (lookup s.backward) same).trans hv')

theorem same_sym {x y : Diagram} (h : Same x y) : Same y x := ⟨.sym h.1,h.2.symm⟩
theorem same_trans {x y z : Diagram} (h : Same x y) (j : Same y z) : Same x z :=
  ⟨.chain h.1 j.1,h.2.trans j.2⟩

/-- The actual canonical Python KKD1 input and its new-to-old label table. -/
def canonical84 : Diagram := ⟨[-1, -2, -3, -4, 5, 6, -7, -8, 9, 10, -11, -12, 13, -14, -15, 16, -17, -5, 18, 19, -10, -20, 21, 22, -23, 24, 14, 25, 2, 26, 27, 28, 29, -30, 31, 32, -33, -34, 35, 36, -37, -38, 39, -29, -40, 41, -42, -43, 44, 33, -45, -46, 38, 47, -48, -27, -49, -50, 51, 42, -52, -31, 46, 53, -36, -54, 55, 48, -56, -39, 30, 57, -41, -58, 50, 59, -60, -35, 61, 45, -32, -62, 43, 63, -59, -64, -26, -55, 65, 37, -53, -61, 34, 66, -63, -51, 58, -67, -28, 56, -47, -65, 54, 60, -66, -44, 62, 52, -57, 40, 67, 49, 64, 3, 68, 15, 69, -70, 71, 72, -73, -9, 74, 75, -6, -76, 77, -69, -24, 78, -79, -80, 20, 73, -81, -82, 76, 17, -83, -68, -25, -84, 12, 79, -22, -71, 82, 7, -75, -18, 4, 83, -16, -77, 70, 23, -78, -13, 84, 1, -19, -74, 8, 81, -72, -21, 80, 11], ([1, 1, 3, 3, 3, 1, 1, 3, 3, 1, 1, 3, 3, 1, 3, 1, 1, 3, 1, 3, 3, 1, 1, 3, 3, 3, 1, 3, 1, 3, 3, 1, 1, 3, 3, 1, 1, 3, 3, 3, 1, 1, 3, 3, 1, 3, 1, 1, 3, 3, 3, 1, 1, 3, 3, 1, 1, 3, 1, 1, 3, 3, 1, 1, 3, 1, 1, 1, 1, 3, 3, 1, 1, 3, 1, 3, 3, 1, 1, 3, 1, 3, 1, 3] : List Int).map (fun v => v-2)⟩
def canonicalWitness : Witness :=
  let backward := [34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 42, 3, 31, 22, 29, 35, 19, 37, 27, 32, 15, 24, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 2, 4, 5, 6, 7, 8, 10, 11, 13, 14, 16, 17, 18, 20, 21, 23, 25]
  let forward := (List.range 84).map fun i => 1 + backward.idxOf (i+1)
  ⟨55,forward,backward⟩

theorem canonical_start : Same d84 canonical84 :=
  compare_sound (s := canonicalWitness) (by decide +kernel)

theorem reject_sign :
    compare d84 ⟨canonical84.visits, canonical84.hands.map (- ·)⟩ canonicalWitness = false := by
  decide +kernel

end KT84.Equivalence
namespace KT84.Replay
open H7.Raw H7.Raw.Local KT84.Kernel KT84.Equivalence

/-- A finite list for each directed move kind, with duplicate targets
    permitted. The coverage proof is separate from checking membership. -/
private theorem splitAnd {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  simpa only [Bool.and_eq_true] using h

private theorem splitOr {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a <;> cases b <;> simp_all

structure Menus where
  up : Diagram → List Diagram
  down : Diagram → List Diagram
  side : Diagram → List Diagram

structure Covers (m : Menus) : Prop where
  up : ∀ a x y, Same a x → moves.birth x y → crossings y ≤ 87 →
    ∃ z ∈ m.up a, Same z y
  down : ∀ a x y, Same a x → moves.lower x y → ∃ z ∈ m.down a, Same z y
  side : ∀ a x y, Same a x → moves.third x y → ∃ z ∈ m.side a, Same z y

theorem kept_carry {rows : List Diagram} {x y : Diagram} (k : Kept rows x)
    (h : Same x y) : Kept rows y := by
  obtain ⟨a,ha,n,e⟩ := k
  exact ⟨a,ha,n,same_trans e h⟩

structure Address where
  row : Nat
  names : Witness

/-- A per-output selector is untrusted. An out-of-range row, a
    sub-floor target, or an invalid orbit witness returns false. -/
def member (rows : List Diagram) (x : Diagram) (a : Option Address) : Bool :=
  match a with
  | none => false
  | some ref =>
    match (d84 :: rows)[ref.row]? with
    | none => false
    | some y => decide (84 ≤ crossings y) && compare y x ref.names

theorem member_sound {rows x a} (ok : member rows x a = true) : Kept rows x := by
  unfold member at ok
  split at ok
  · contradiction
  · split at ok
    · contradiction
    · rename_i y h
      obtain ⟨floor,eq⟩ := splitAnd ok
      exact ⟨y,List.mem_of_getElem? h,of_decide_eq_true floor,compare_sound eq⟩

/-- fold uses one checked descent and its membership address on the
    result. A checker for generating this proof can be substituted. -/
structure Folding (rows : List Diagram) where
  test : Diagram → Bool
  sound : ∀ x, test x = true → crossings x = 87 ∧ ∃ a, moves.lower x a ∧ Kept rows a

variable (rows : List Diagram) (m : Menus) (addr : Diagram → Option Address) (f : Folding rows)

def keptB (x : Diagram) := member rows x (addr x)

def examine (x : Diagram) : Bool :=
  (m.down x).all (keptB rows addr) &&
  (m.side x).all (fun y => keptB rows addr y || f.test y)

def rowOK (a : Diagram) : Bool :=
  examine rows m addr f a &&
  (m.up a).all fun y =>
    (if crossings y < 87 then keptB rows addr y else true) &&
    (if crossings y = 87 then examine rows m addr f y else true)

def check : Bool := (d84 :: rows).all (rowOK rows m addr f)

theorem examined {a x : Diagram} (cov : Covers m) (hax : Same a x)
    (ok : examine rows m addr f a = true) : Examined moves (Kept rows) x := by
  obtain ⟨dn,side⟩ := splitAnd ok
  constructor
  · intro y down
    obtain ⟨z,hz,zy⟩ := cov.down a x y hax down
    exact kept_carry (member_sound (List.all_eq_true.mp dn z hz)) zy
  · intro y third
    obtain ⟨z,hz,zy⟩ := cov.side a x y hax third
    rcases splitOr (List.all_eq_true.mp side z hz) with kept | folded
    · exact .inl (kept_carry (member_sound kept) zy)
    obtain ⟨rank,parent,edge,hp⟩ := f.sound z folded
    have vy : KT84.Surface.Valid y := third.2.1
    exact .inr ⟨zy.2.symm.trans rank,parent,
      ⟨vy,edge.2.1,down_orbit zy (same_refl parent) edge.2.2⟩,hp⟩

theorem checked_closure (cov : Covers m) (ok : check rows m addr f = true) : Closure rows := by
  have every := List.all_eq_true.mp ok
  constructor
  · intro x y hx edge cap
    obtain ⟨a,ha,_,ax⟩ := hx
    obtain ⟨z,hz,zy⟩ := cov.up a x y ax edge (Nat.le_of_lt cap)
    have hzcap : crossings z < 87 := by rw [zy.2]; exact cap
    have rule := (splitAnd (every a ha)).2
    have landing := (splitAnd (List.all_eq_true.mp rule z hz)).1
    simp only [ite_eq_left hzcap] at landing
    exact kept_carry (member_sound landing) zy
  · intro x hx
    obtain ⟨a,ha,_,ax⟩ := hx
    exact examined rows m addr f cov ax (splitAnd (every a ha)).1
  · intro x y hx edge top
    obtain ⟨a,ha,_,ax⟩ := hx
    obtain ⟨z,hz,zy⟩ := cov.up a x y ax edge (Nat.le_of_eq top)
    have hzcap := zy.2.trans top
    have rule := (splitAnd (every a ha)).2
    have expanded := (splitAnd (List.all_eq_true.mp rule z hz)).2
    simp only [ite_eq_left hzcap] at expanded
    exact examined rows m addr f cov zy expanded

theorem reject_absent : member [] d84 none = false := rfl
theorem reject_out_of_range : member [] d84 (some ⟨1,⟨0,[],[]⟩⟩) = false := rfl

end KT84.Replay
namespace KT84.Guarded
open H7.Raw H7.Raw.Local KT84.Surface KT84.Equivalence
open KT84.Kernel (triangle output same_refl)

def directTriangle (d e : Diagram) : Prop :=
  ∃ a p q r, Valid a ∧ Same d a ∧ triangle a p q r = true ∧
    Valid (output a p q r) ∧ Same (output a p q r) e

def third (d e : Diagram) : Prop :=
  Valid d ∧ Valid e ∧ (directTriangle d e ∨ directTriangle e d)

def relation := model Valid third

/-- The typed candidates cannot contain malformed stored diagrams. -/
abbrev Cell := { d : Diagram // Valid d }
def rootCell : Cell := ⟨d84,valid_start⟩

def kept (rows : List Cell) (x : Diagram) : Prop :=
  Valid x ∧ ∃ a ∈ rootCell :: rows, 84 ≤ crossings a.val ∧ Same a.val x

theorem start (rows : List Cell) : kept rows d84 :=
  ⟨valid_start,rootCell,by simp,by decide,same_refl _⟩

theorem floor {rows x} (h : kept rows x) : 84 ≤ crossings x := by
  obtain ⟨_,a,_,n,s⟩ := h
  exact s.2 ▸ n

theorem carry {rows x y} (h : kept rows x) (vy : Valid y) (s : Same x y) : kept rows y := by
  obtain ⟨_,a,ha,n,t⟩ := h
  exact ⟨vy,a,ha,n,same_trans t s⟩

/-- Every stored or streamed representative and every generated endpoint
    is typed. Covers quantifies only over actual cells on both sides. -/
structure Menus where
  up : Cell → List Cell
  down : Cell → List Cell
  side : Cell → List Cell

structure Covers (m : Menus) : Prop where
  up : ∀ (a : Cell) x y, Same a.val x → relation.birth x y → crossings y ≤ 87 →
    ∃ z ∈ m.up a, Same z.val y
  down : ∀ (a : Cell) x y, Same a.val x → relation.lower x y → ∃ z ∈ m.down a, Same z.val y
  side : ∀ (a : Cell) x y, Same a.val x → relation.third x y → ∃ z ∈ m.side a, Same z.val y

/-- Reflection on an actual face table is one way to construct any cell. -/
def readCell (d : Diagram) (t : KamuiKnot.Sphere.FaceTable) : Option Cell :=
  if h : validSigns d = true ∧ KamuiKnot.Sphere.check (diagram d) t = true
  then some ⟨d,h.1,t,h.2⟩ else none

def member (rows : List Cell) (x : Cell) (addr : Option KT84.Replay.Address) : Bool :=
  match addr with
  | none => false
  | some ref =>
    match (rootCell :: rows)[ref.row]? with
    | none => false
    | some y => decide (84 ≤ crossings y.val) && compare y.val x.val ref.names

private theorem splitAnd {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  simpa only [Bool.and_eq_true] using h
private theorem splitOr {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a <;> cases b <;> simp_all

theorem member_sound {rows x addr} (ok : member rows x addr = true) : kept rows x.val := by
  unfold member at ok
  split at ok
  · contradiction
  · split at ok
    · contradiction
    · rename_i y h
      obtain ⟨cost,eq⟩ := splitAnd ok
      exact ⟨x.property,y,List.mem_of_getElem? h,of_decide_eq_true cost,compare_sound eq⟩

structure Fold (rows : List Cell) where
  test : Cell → Bool
  sound : ∀ x, test x = true → crossings x.val = 87 ∧ ∃ a, relation.lower x.val a ∧ kept rows a

variable (rows : List Cell) (m : Menus) (addr : Cell → Option KT84.Replay.Address) (f : Fold rows)

def examine (a : Cell) : Bool :=
  (m.down a).all (fun x => member rows x (addr x)) &&
  (m.side a).all (fun x => member rows x (addr x) || f.test x)

def rowOK (a : Cell) :=
  examine rows m addr f a &&
  (m.up a).all fun y =>
    (if crossings y.val < 87 then member rows y (addr y) else true) &&
    (if crossings y.val = 87 then examine rows m addr f y else true)

def check := (rootCell :: rows).all (rowOK rows m addr f)

theorem examined {a : Cell} {x : Diagram} (cov : Covers m) (hax : Same a.val x)
    (ok : examine rows m addr f a = true) : Examined relation (kept rows) x := by
  obtain ⟨dn,side⟩ := splitAnd ok
  constructor
  · intro y down
    obtain ⟨z,hz,zy⟩ := cov.down a x y hax down
    exact carry (member_sound (List.all_eq_true.mp dn z hz)) down.2.1 zy
  · intro y step
    obtain ⟨z,hz,zy⟩ := cov.side a x y hax step
    rcases splitOr (List.all_eq_true.mp side z hz) with yes | folded
    · exact .inl (carry (member_sound yes) step.2.1 zy)
    obtain ⟨rank,parent,edge,hp⟩ := f.sound z folded
    exact .inr ⟨zy.2.symm.trans rank,parent,
      ⟨step.2.1,edge.2.1,down_orbit zy (same_refl parent) edge.2.2⟩,hp⟩

theorem checked_audit (cov : Covers m) (ok : check rows m addr f = true) : Audit relation (kept rows) := by
  have every := List.all_eq_true.mp ok
  refine ⟨start rows,fun _ h => floor h,?_,?_,?_⟩
  · intro x y hx edge cap
    obtain ⟨_,a,ha,_,ax⟩ := hx
    obtain ⟨z,hz,zy⟩ := cov.up a x y ax edge (Nat.le_of_lt cap)
    have hzcap : crossings z.val < 87 := by rw [zy.2]; exact cap
    have r := (splitAnd (every a ha)).2
    have landing := (splitAnd (List.all_eq_true.mp r z hz)).1
    simp only [ite_eq_left hzcap] at landing
    exact carry (member_sound landing) edge.2.1 zy
  · intro x hx
    obtain ⟨_,a,ha,_,ax⟩ := hx
    exact examined rows m addr f cov ax (splitAnd (every a ha)).1
  · intro x y hx edge top
    obtain ⟨_,a,ha,_,ax⟩ := hx
    obtain ⟨z,hz,zy⟩ := cov.up a x y ax edge (Nat.le_of_eq top)
    have hzcap := zy.2.trans top
    have r := (splitAnd (every a ha)).2
    have expanded := (splitAnd (List.all_eq_true.mp r z hz)).2
    simp only [ite_eq_left hzcap] at expanded
    exact examined rows m addr f cov zy expanded

theorem first_drop {G : Type} {geo : G → G → Prop} {count : G → Nat}
    {rep : G → Diagram → Prop} {s t : G} {k : Nat}
    (cov : Covers m) (ok : check rows m addr f = true)
    (count_eq : ∀ g x, rep g x → count g = crossings x)
    (one : ∀ g h x, geo g h → rep g x →
      ∃ y, rep h y ∧ (x = y ∨ relation.move x y))
    (hs : rep s d84) (p : PeakPath geo count s t k) (small : count t ≤ 83) : 88 ≤ k :=
  KT84.physical_first_drop relation (kept rows) (checked_audit rows m addr f cov ok)
    count_eq one hs p small

def badHand : Diagram := ⟨d84.visits, 1 :: 0 :: d84.hands.drop 2⟩
theorem zero_counterexample : Same d84 badHand ∧ ¬Valid badHand := by
  refine ⟨⟨Orbit.refl _, rfl⟩,?_⟩
  intro v
  have bad : validSigns badHand = false := rfl
  exact Bool.noConfusion (bad.symm.trans v.1)

def small : Diagram := ⟨[1,-1],[-1]⟩
def outOfRange : Diagram := ⟨[2,-2],[-1]⟩

theorem range_counterexample : Valid small ∧ Same small outOfRange ∧ ¬Valid outOfRange := by
  refine ⟨⟨rfl,[[0],[1],[2,3]],rfl⟩,compare_sound (s := ⟨0,[2],[0,1]⟩) rfl,?_⟩
  rintro ⟨_,t,accepted⟩
  have part := (KamuiKnot.Sphere.check_sound _ _ accepted).1
  have impossible : KamuiKnot.Sphere.incidenceOK (diagram outOfRange) t = false := by
    simp [KamuiKnot.Sphere.incidenceOK, diagram, outOfRange,
      KamuiKnot.Sphere.occurrences, KamuiKnot.Sphere.visitMatches, List.range_succ]
  exact Bool.noConfusion (impossible.symm.trans part)

end KT84.Guarded


/- KT84-01-04. Actual rows 0,1,1798 and two streamed 87-visit states.
   Input tables exported by Export04.py are untrusted witnesses. -/
namespace KT84.Piece04
open H7.Raw H7.Raw.Local KT84.Surface KT84.Kernel KT84.Equivalence
set_option maxRecDepth 24000
set_option maxHeartbeats 8000000
def row1 : Diagram := ⟨[85, -85, 1, 2, 3, 4, -5, 6, 7, -8, -9, 10, 11, -12, -13, 14, -4, -15, 16, -17, -18, 19, 8, -20, -21, 13, 22, -23, -2, -24, -25, 26, 17, -27, -6, 21, 28, -11, -29, 30, 23, -31, -14, 5, 32, -16, -33, 25, 34, -35, -10, 36, 20, -7, -37, 18, 38, -34, -39, -1, -30, 40, 12, -28, -36, 9, 41, -38, -26, 33, -42, -3, 31, -22, -40, 29, 35, -41, -19, 37, 27, -32, 15, 42, 24, 39, 43, 44, 45, 46, -47, 48, 49, -50, -51, 52, 53, -54, -55, 56, -46, -57, 58, -59, -60, 61, 50, -62, -63, 55, 64, -65, -44, -66, -67, 68, 59, -69, -48, 63, 70, -53, -71, 72, 65, -73, -56, 47, 74, -58, -75, 67, 76, -77, -52, 78, 62, -49, -79, 60, 80, -76, -81, -43, -72, 82, 54, -70, -78, 51, 83, -80, -68, 75, -84, -45, 73, -64, -82, 71, 77, -83, -61, 79, 69, -74, 57, 84, 66, 81],[1, -1, 1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, 1, -1, -1, 1, 1, -1, 1, -1, -1, 1, 1, 1, -1, -1, 1, 1, -1, -1, 1, -1, -1, 1, 1, -1, -1, 1, -1, -1, 1, -1, 1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, 1, -1, -1, 1, 1, -1, 1, -1, -1, 1, 1, 1, -1, -1, 1, 1, -1, -1, 1, -1, -1, 1, 1, -1, -1, 1, -1, -1, 1]⟩
def row1798 : Diagram := ⟨[81, -86, 1, 2, 3, 4, -5, 6, 7, -8, -9, 10, 11, -12, -13, 14, -4, -15, 16, -17, -18, 19, 8, -20, -21, 13, 22, -23, -2, -24, -25, 26, 17, -27, -6, 21, 28, -11, -29, 30, 23, -31, -14, 5, 32, -16, -33, 25, 34, -35, -10, 36, 20, -7, -37, 18, 38, -34, -39, -1, -30, 40, 12, -28, -36, 9, 41, -38, -26, 33, -42, -3, 31, -22, -40, 29, 35, -41, -19, 37, 27, -32, 15, 42, 24, 39, 86, 43, 85, 44, 45, 46, -47, 48, 49, -50, -51, 52, 53, -54, -55, 56, -46, -57, 58, -59, -60, 61, 50, -62, -63, 55, 64, -65, -44, -66, -67, 68, 59, -69, -48, 63, 70, -53, -71, 72, 65, -73, -56, 47, 74, -58, -75, 67, 76, -77, -52, 78, 62, -49, -79, 60, 80, -76, -43, -81, -72, 82, 54, -70, -78, 51, 83, -80, -68, 75, -84, -45, 73, -64, -82, 71, 77, -83, -61, 79, 69, -74, 57, 84, 66, -85],[1, -1, 1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, 1, -1, -1, 1, 1, -1, 1, -1, -1, 1, 1, 1, -1, -1, 1, 1, -1, -1, 1, -1, -1, 1, 1, -1, -1, 1, -1, -1, 1, -1, 1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, 1, -1, -1, 1, 1, -1, 1, -1, -1, 1, 1, 1, -1, -1, 1, 1, -1, -1, 1, -1, -1, 1, 1, -1, -1, 1, -1, -1, 1, -1]⟩
def tab_row1 : KamuiKnot.Sphere.FaceTable := [[0, 285, 172, 117, 4, 1], [2], [3, 119, 78, 151, 98, 115, 171, 287, 246, 319, 266, 283, 339], [5, 56, 80, 120], [6, 118, 170, 58], [7, 143, 82, 55], [8, 57, 168, 141], [9, 32, 84, 144], [10, 142, 166, 34], [11, 86, 31], [12, 33, 164, 88], [13, 69, 49, 29, 85], [14, 87, 162, 67], [15, 106, 47, 70], [16, 68, 160, 108], [17, 45, 105], [18, 107, 158, 43], [19, 130, 103, 46], [20, 44, 156, 132], [21, 101, 129], [22, 131, 154, 99], [23, 74, 127, 102], [24, 100, 152, 76], [25, 125, 73], [26, 75, 150, 123], [27, 50, 71, 126], [28, 124, 148, 52], [30, 51, 146, 83], [35, 90, 163], [36, 165, 140, 92], [37, 65, 161, 89], [38, 91, 138, 63], [39, 110, 159, 66], [40, 64, 136, 112], [41, 157, 109], [42, 111, 134, 155], [48, 104, 128, 72], [53, 81, 145], [54, 147, 122, 79], [59, 94, 139, 167], [60, 169, 116, 96], [61, 137, 93], [62, 95, 114, 135], [77, 121, 149], [97, 153, 133, 113], [173, 224, 248, 288], [174, 286, 338, 226], [175, 311, 250, 223], [176, 225, 336, 309], [177, 200, 252, 312], [178, 310, 334, 202], [179, 254, 199], [180, 201, 332, 256], [181, 237, 217, 197, 253], [182, 255, 330, 235], [183, 274, 215, 238], [184, 236, 328, 276], [185, 213, 273], [186, 275, 326, 211], [187, 298, 271, 214], [188, 212, 324, 300], [189, 269, 297], [190, 299, 322, 267], [191, 242, 295, 270], [192, 268, 320, 244], [193, 293, 241], [194, 243, 318, 291], [195, 218, 239, 294], [196, 292, 316, 220], [198, 219, 314, 251], [203, 258, 331], [204, 333, 308, 260], [205, 233, 329, 257], [206, 259, 306, 231], [207, 278, 327, 234], [208, 232, 304, 280], [209, 325, 277], [210, 279, 302, 323], [216, 272, 296, 240], [221, 249, 313], [222, 315, 290, 247], [227, 262, 307, 335], [228, 337, 284, 264], [229, 305, 261], [230, 263, 282, 303], [245, 289, 317], [265, 321, 301, 281]]
theorem v_row1 : Valid row1 := ⟨by decide +kernel,tab_row1,by decide +kernel⟩
def tab_seamHigh : KamuiKnot.Sphere.FaceTable := [[0, 293, 180], [1, 177], [2, 179, 295, 254, 327, 274, 291, 347, 178, 3, 7, 123, 82, 155, 102, 119, 175], [4, 176, 121, 8, 5], [6], [9, 60, 84, 124], [10, 122, 174, 62], [11, 147, 86, 59], [12, 61, 172, 145], [13, 36, 88, 148], [14, 146, 170, 38], [15, 90, 35], [16, 37, 168, 92], [17, 73, 53, 33, 89], [18, 91, 166, 71], [19, 110, 51, 74], [20, 72, 164, 112], [21, 49, 109], [22, 111, 162, 47], [23, 134, 107, 50], [24, 48, 160, 136], [25, 105, 133], [26, 135, 158, 103], [27, 78, 131, 106], [28, 104, 156, 80], [29, 129, 77], [30, 79, 154, 127], [31, 54, 75, 130], [32, 128, 152, 56], [34, 55, 150, 87], [39, 94, 167], [40, 169, 144, 96], [41, 69, 165, 93], [42, 95, 142, 67], [43, 114, 163, 70], [44, 68, 140, 116], [45, 161, 113], [46, 115, 138, 159], [52, 108, 132, 76], [57, 85, 149], [58, 151, 126, 83], [63, 98, 143, 171], [64, 173, 120, 100], [65, 141, 97], [66, 99, 118, 139], [81, 125, 153], [101, 157, 137, 117], [181, 232, 256, 296], [182, 294, 346, 234], [183, 319, 258, 231], [184, 233, 344, 317], [185, 208, 260, 320], [186, 318, 342, 210], [187, 262, 207], [188, 209, 340, 264], [189, 245, 225, 205, 261], [190, 263, 338, 243], [191, 282, 223, 246], [192, 244, 336, 284], [193, 221, 281], [194, 283, 334, 219], [195, 306, 279, 222], [196, 220, 332, 308], [197, 277, 305], [198, 307, 330, 275], [199, 250, 303, 278], [200, 276, 328, 252], [201, 301, 249], [202, 251, 326, 299], [203, 226, 247, 302], [204, 300, 324, 228], [206, 227, 322, 259], [211, 266, 339], [212, 341, 316, 268], [213, 241, 337, 265], [214, 267, 314, 239], [215, 286, 335, 242], [216, 240, 312, 288], [217, 333, 285], [218, 287, 310, 331], [224, 280, 304, 248], [229, 257, 321], [230, 323, 298, 255], [235, 270, 315, 343], [236, 345, 292, 272], [237, 313, 269], [238, 271, 290, 311], [253, 297, 325], [273, 329, 309, 289]]
theorem v_seamHigh : Valid seamHigh := ⟨by decide +kernel,tab_seamHigh,by decide +kernel⟩
def tab_landing : KamuiKnot.Sphere.FaceTable := [[0, 181, 232, 256, 296], [1, 177, 293], [2, 295, 254, 327, 274, 291, 178, 3, 7, 123, 82, 155, 102, 119, 175], [4, 176, 121, 8, 5], [6], [9, 60, 84, 124], [10, 122, 174, 62], [11, 147, 86, 59], [12, 61, 172, 145], [13, 36, 88, 148], [14, 146, 170, 38], [15, 90, 35], [16, 37, 168, 92], [17, 73, 53, 33, 89], [18, 91, 166, 71], [19, 110, 51, 74], [20, 72, 164, 112], [21, 49, 109], [22, 111, 162, 47], [23, 134, 107, 50], [24, 48, 160, 136], [25, 105, 133], [26, 135, 158, 103], [27, 78, 131, 106], [28, 104, 156, 80], [29, 129, 77], [30, 79, 154, 127], [31, 54, 75, 130], [32, 128, 152, 56], [34, 55, 150, 87], [39, 94, 167], [40, 169, 144, 96], [41, 69, 165, 93], [42, 95, 142, 67], [43, 114, 163, 70], [44, 68, 140, 116], [45, 161, 113], [46, 115, 138, 159], [52, 108, 132, 76], [57, 85, 149], [58, 151, 126, 83], [63, 98, 143, 171], [64, 173, 120, 100], [65, 141, 97], [66, 99, 118, 139], [81, 125, 153], [101, 157, 137, 117], [179, 347, 294], [180, 292, 272, 236, 345], [182, 346, 234], [183, 319, 258, 231], [184, 233, 344, 317], [185, 208, 260, 320], [186, 318, 342, 210], [187, 262, 207], [188, 209, 340, 264], [189, 245, 225, 205, 261], [190, 263, 338, 243], [191, 282, 223, 246], [192, 244, 336, 284], [193, 221, 281], [194, 283, 334, 219], [195, 306, 279, 222], [196, 220, 332, 308], [197, 277, 305], [198, 307, 330, 275], [199, 250, 303, 278], [200, 276, 328, 252], [201, 301, 249], [202, 251, 326, 299], [203, 226, 247, 302], [204, 300, 324, 228], [206, 227, 322, 259], [211, 266, 339], [212, 341, 316, 268], [213, 241, 337, 265], [214, 267, 314, 239], [215, 286, 335, 242], [216, 240, 312, 288], [217, 333, 285], [218, 287, 310, 331], [224, 280, 304, 248], [229, 257, 321], [230, 323, 298, 255], [235, 270, 315, 343], [237, 313, 269], [238, 271, 290, 311], [253, 297, 325], [273, 329, 309, 289]]
theorem v_landing : Valid landing := ⟨by decide +kernel,tab_landing,by decide +kernel⟩
def tab_row1798 : KamuiKnot.Sphere.FaceTable := [[0, 177, 228, 252, 292], [1, 173, 289], [2, 291, 250, 323, 270, 287, 174, 3, 119, 78, 151, 98, 115, 171], [4, 172, 117], [5, 56, 80, 120], [6, 118, 170, 58], [7, 143, 82, 55], [8, 57, 168, 141], [9, 32, 84, 144], [10, 142, 166, 34], [11, 86, 31], [12, 33, 164, 88], [13, 69, 49, 29, 85], [14, 87, 162, 67], [15, 106, 47, 70], [16, 68, 160, 108], [17, 45, 105], [18, 107, 158, 43], [19, 130, 103, 46], [20, 44, 156, 132], [21, 101, 129], [22, 131, 154, 99], [23, 74, 127, 102], [24, 100, 152, 76], [25, 125, 73], [26, 75, 150, 123], [27, 50, 71, 126], [28, 124, 148, 52], [30, 51, 146, 83], [35, 90, 163], [36, 165, 140, 92], [37, 65, 161, 89], [38, 91, 138, 63], [39, 110, 159, 66], [40, 64, 136, 112], [41, 157, 109], [42, 111, 134, 155], [48, 104, 128, 72], [53, 81, 145], [54, 147, 122, 79], [59, 94, 139, 167], [60, 169, 116, 96], [61, 137, 93], [62, 95, 114, 135], [77, 121, 149], [97, 153, 133, 113], [175, 343, 290], [176, 288, 268, 232, 341], [178, 342, 230], [179, 315, 254, 227], [180, 229, 340, 313], [181, 204, 256, 316], [182, 314, 338, 206], [183, 258, 203], [184, 205, 336, 260], [185, 241, 221, 201, 257], [186, 259, 334, 239], [187, 278, 219, 242], [188, 240, 332, 280], [189, 217, 277], [190, 279, 330, 215], [191, 302, 275, 218], [192, 216, 328, 304], [193, 273, 301], [194, 303, 326, 271], [195, 246, 299, 274], [196, 272, 324, 248], [197, 297, 245], [198, 247, 322, 295], [199, 222, 243, 298], [200, 296, 320, 224], [202, 223, 318, 255], [207, 262, 335], [208, 337, 312, 264], [209, 237, 333, 261], [210, 263, 310, 235], [211, 282, 331, 238], [212, 236, 308, 284], [213, 329, 281], [214, 283, 306, 327], [220, 276, 300, 244], [225, 253, 317], [226, 319, 294, 251], [231, 266, 311, 339], [233, 309, 265], [234, 267, 286, 307], [249, 293, 321], [269, 325, 305, 285]]
theorem v_row1798 : Valid row1798 := ⟨by decide +kernel,tab_row1798,by decide +kernel⟩


theorem birth01 : moves.birth d84 row1 := by
  refine ⟨valid_start, v_row1, ?_⟩
  refine Up.one (w := decode d84) (i := 0) (p := true) (h := true) ?_ (.inl rfl) ?_
  · exact literal_base rfl rfl rfl
  · exact literal (by decide +kernel) (by decide +kernel)

theorem descent10 : moves.lower row1 d84 := by
  refine ⟨v_row1, valid_start, ?_⟩
  refine Down.one (a := []) (b := decode d84) (x := 85) (p := true) (h := true)
    (.inr rfl) rfl (by unfold Clear; decide +kernel) ?_ ?_
  · exact literal (by decide +kernel) (by decide +kernel)
  · exact literal_base (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem to87 : moves.birth row1 seamHigh := by
  refine ⟨v_row1, v_seamHigh, ?_⟩
  refine Up.two (w := decode row1) (i := 0) (g := 86) (p := false) (h := true) (r := true)
      ?_ (.inr (by decide +kernel)) ?_
  · exact literal_base rfl rfl rfl
  · exact literal (by decide +kernel) (by decide +kernel)

theorem seam : moves.third seamHigh landing :=
  ⟨v_seamHigh,v_landing,Or.inl seam_triangle⟩

theorem fold1798 : moves.lower landing row1798 := by
  refine ⟨v_landing,v_row1798,?_⟩
  refine Down.one (a := (decode landing).take 2) (b := (decode landing).drop 4)
    (x := 85) (p := true) (h := true) (.inl ?_) ?_ ?_ ?_ ?_
  · decide +kernel
  · unfold Clear; decide +kernel
  · unfold Clear; decide +kernel
  · exact literal (by decide +kernel) (by decide +kernel)
  · exact literal_base (by decide +kernel) (by decide +kernel) (by decide +kernel)

def core := [row1,row1798]
def ident (n : Nat) : Witness := ⟨0,List.range' 1 n,List.range' 1 n⟩
theorem addr1 : Kept core row1 :=
  Replay.member_sound (a := some ⟨1,ident 85⟩) (by decide +kernel)
theorem addr1798 : Kept core row1798 :=
  Replay.member_sound (a := some ⟨2,ident 86⟩) (by decide +kernel)
theorem checked_segment :
    Kept core row1 ∧ Kept core d84 ∧ Streamed moves (Kept core) seamHigh ∧
    Inside moves (Kept core) landing ∧ Kept core row1798 :=
  ⟨addr1,start core,⟨rfl,row1,addr1,to87⟩,fold_top (m := moves)
    (keep := Kept core) (y := landing) seam_output.2 row1798 fold1798 addr1798,addr1798⟩

end KT84.Piece04
namespace KT84.CheckedSegment
open H7.Raw H7.Raw.Local KT84.Surface KT84.Guarded
open KT84.Kernel (seamHigh landing same_refl)
open KT84.Piece04 (row1 row1798 v_row1 v_row1798 v_seamHigh v_landing ident)
set_option maxRecDepth 24000
set_option maxHeartbeats 8000000

/-- Row numbers here are addresses in a two-row excerpt. The original
    global row identities are the diagram literals imported from Piece04. -/
def firstRow : Cell := ⟨row1,v_row1⟩
def lastRow : Cell := ⟨row1798,v_row1798⟩
def excerpt := [firstRow,lastRow]

theorem first_member : kept excerpt row1 :=
  member_sound (x := firstRow) (addr := some ⟨1,ident 85⟩) (by decide +kernel)
theorem last_member : kept excerpt row1798 :=
  member_sound (x := lastRow) (addr := some ⟨2,ident 86⟩) (by decide +kernel)

theorem guarded_seam : relation.third seamHigh landing :=
  ⟨v_seamHigh,v_landing,.inl ⟨seamHigh,0,293,180,v_seamHigh,same_refl _,
    by decide +kernel,v_landing,same_refl _⟩⟩

theorem segment : PeakPath relation.move crossings d84 row1798 87 :=
  by
    have e₁ : relation.move d84 row1 := Or.inl KT84.Piece04.birth01
    have e₂ : relation.move row1 seamHigh := Or.inl KT84.Piece04.to87
    have e₃ : relation.move seamHigh landing := Or.inr (Or.inr guarded_seam)
    have e₄ : relation.move landing row1798 := Or.inr (Or.inl KT84.Piece04.fold1798)
    exact PeakPath.step e₁ (PeakPath.step e₂ (PeakPath.step e₃
      (PeakPath.step e₄ (PeakPath.done row1798))))


theorem top_fold : Streamed relation (kept excerpt) seamHigh ∧
    Inside relation (kept excerpt) landing :=
  ⟨⟨rfl,row1,first_member,KT84.Piece04.to87⟩,
    fold_top (m := relation) (keep := kept excerpt) (y := landing)
      KT84.Kernel.seam_output.2 row1798 KT84.Piece04.fold1798 last_member⟩

/-- A concrete face successor changes even though the old word comparison
    accepts the mutation. Dart 1 crosses the edge into visit 1, label 2. -/
theorem altered_rotation :
    KamuiKnot.Sphere.faceNext (diagram d84) 1 ≠
    KamuiKnot.Sphere.faceNext (diagram badHand) 1 := by decide +kernel

theorem reject_invalid {d : Diagram} (bad : ¬Valid d) :
    (∀ t, readCell d t = none) ∧ (∀ rows, ¬kept rows d) := by
  constructor
  · intro t
    unfold readCell
    split
    · rename_i h
      exact (bad ⟨h.1,t,h.2⟩).elim
    · rfl
  · exact fun _ h => bad h.1

theorem refuse_both (rows : List Cell) (t : KamuiKnot.Sphere.FaceTable) :
    readCell badHand t = none ∧ ¬kept rows badHand ∧
    readCell outOfRange t = none ∧ ¬kept rows outOfRange :=
  ⟨(reject_invalid zero_counterexample.2).1 t,
   (reject_invalid zero_counterexample.2).2 rows,
   (reject_invalid range_counterexample.2.2).1 t,
   (reject_invalid range_counterexample.2.2).2 rows⟩

#print axioms altered_rotation
#print axioms refuse_both
#print axioms guarded_seam
#print axioms segment
#print axioms top_fold
end KT84.CheckedSegment
