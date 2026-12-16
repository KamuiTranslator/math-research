import KT84Words_K80b
import Fold

/- Finite tests for one polygon with 330 vertices: the picture is regular,
   the listed spots are all its crossings, and they spell a diagram. Rows
   of determinants are read along the polygon, one edge at a time. -/
namespace KT84.Picture
open H7.Raw H7.Raw.Local KT84.Surface KT84.Actual
open KT84.Fold (below below_iff off off_ne dt cr vert_at vert_next)
set_option maxHeartbeats 4000000

/-- Edge i at its crossing with edge j, the number of the crossing, and
    whether edge i is over there. -/
structure Spot where
  i : Nat
  j : Nat
  m : Nat
  o : Bool

theorem beq_self (n : Nat) : Nat.beq n n = true := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

def walkI (f : Nat → V3 → V3 → Bool) (a : V3) : Nat → V3 → List V3 → Bool
  | k, p, [] => f k p a
  | k, p, q::r => f k p q && walkI f a (k+1) q r

theorem walkI_get (f : Nat → V3 → V3 → Bool) (a : V3) (l : List V3) :
    ∀ j p, walkI f a j p l = true → ∀ k, k < l.length+1 →
      f (j+k) ((p::l)[k]?.getD ⟨0,0,0⟩) ((l++[a])[k]?.getD ⟨0,0,0⟩) = true := by
  induction l with
  | nil =>
    intro j p h k hk
    have e : k = 0 := by
      rw [List.length_nil] at hk
      omega
    subst e
    exact h
  | cons q r ih =>
    intro j p h k hk
    have h' : (f j p q && walkI f a (j+1) q r) = true := h
    rw [Bool.and_eq_true] at h'
    cases k with
    | zero => exact h'.1
    | succ k =>
      have g := ih (j+1) q h'.2 k (by
        rw [List.length_cons] at hk
        omega)
      have e : j+1+k = j+(k+1) := by omega
      rw [e] at g
      exact g

/-! ## Determinants -/

theorem det_dt (a b c : V3) : det a b c = dt (cr a b) c := by
  show det a b c = (a.y*b.z-a.z*b.y)*c.x+(a.z*b.x-a.x*b.z)*c.y+(a.x*b.y-a.y*b.x)*c.z
  unfold det
  grind

def hit (n a b p q : V3) : Bool :=
  (below (dt n p) 0 && (below 0 (dt n q) &&
    (below 0 (dt (cr p q) a) && below (dt (cr p q) b) 0))) ||
  (below 0 (dt n p) && (below (dt n q) 0 &&
    (below (dt (cr p q) a) 0 && below 0 (dt (cr p q) b))))

theorem hit_sg (P : Knot) (i j : Nat) :
    hit (cr (vert P i) (vert P (i+1))) (vert P i) (vert P (i+1)) (vert P j) (vert P (j+1)) =
      true ↔ Sg P i j := by
  have e1 : dt (cr (vert P i) (vert P (i+1))) (vert P j) = d1 P i j := (det_dt _ _ _).symm
  have e2 : dt (cr (vert P i) (vert P (i+1))) (vert P (j+1)) = d2 P i j := (det_dt _ _ _).symm
  have e3 : dt (cr (vert P j) (vert P (j+1))) (vert P i) = d1 P j i := (det_dt _ _ _).symm
  have e4 : dt (cr (vert P j) (vert P (j+1))) (vert P (i+1)) = d2 P j i := (det_dt _ _ _).symm
  unfold hit
  rw [e1,e2,e3,e4]
  constructor
  · intro h
    simp only [Bool.or_eq_true,Bool.and_eq_true,below_iff] at h
    exact h
  · intro h
    simp only [Bool.or_eq_true,Bool.and_eq_true,below_iff]
    exact h

/-! ## One row -/

def mem (j : Nat) (l : List Nat) : Bool := l.any (Nat.beq j)

def tab : List Spot → Nat → List Nat
  | [], _ => []
  | v::l, i => cond (Nat.beq v.i i) (v.j::tab l i) (tab l i)

def cell (n a b : V3) (i i' : Nat) (js : List Nat) (j : Nat) (p q : V3) : Bool :=
  ((Nat.beq j i || Nat.beq j i') || off (dt n p)) &&
    cond (hit n a b p q) (mem j js) (Bool.not (mem j js))

def row (P : Knot) (T : List Spot) (i : Nat) : Bool :=
  match P with
  | [] => false
  | a::r => walkI (cell (cr (vert (a::r) i) (vert (a::r) (i+1))) (vert (a::r) i)
      (vert (a::r) (i+1)) i ((i+1)%(a::r).length) (tab T i)) a 0 a r

theorem row_get {P : Knot} {T : List Spot} {i : Nat} (h : row P T i = true) :
    ∀ j, j < P.length → cell (cr (vert P i) (vert P (i+1))) (vert P i) (vert P (i+1)) i
      ((i+1)%P.length) (tab T i) j (vert P j) (vert P (j+1)) = true := by
  cases P with
  | nil => exact absurd (show false = true from h) (by decide)
  | cons a r =>
    intro j hj
    have h' : walkI (cell (cr (vert (a::r) i) (vert (a::r) (i+1))) (vert (a::r) i)
        (vert (a::r) (i+1)) i ((i+1)%(a::r).length) (tab T i)) a 0 a r = true := h
    have g := walkI_get _ a r 0 a h' j hj
    rw [Nat.zero_add] at g
    have e1 : vert (a::r) j = (a::r)[j]?.getD ⟨0,0,0⟩ := vert_at hj
    have e2 : vert (a::r) (j+1) = (r++[a])[j]?.getD ⟨0,0,0⟩ := vert_next a r hj
    rw [← e1,← e2] at g
    exact g

theorem mem_iff (T : List Spot) (i j : Nat) :
    mem j (tab T i) = true ↔ ∃ v, v ∈ T ∧ v.i = i ∧ v.j = j := by
  induction T with
  | nil =>
    constructor
    · intro h
      exact absurd (show false = true from h) (by decide)
    · rintro ⟨v,hv,_⟩
      cases hv
  | cons v l ih =>
    cases e : Nat.beq v.i i with
    | true =>
      have k : tab (v::l) i = v.j::tab l i :=
        congrArg (fun b : Bool => cond b (v.j::tab l i) (tab l i)) e
      rw [k]
      constructor
      · intro h
        have h' : (Nat.beq j v.j || mem j (tab l i)) = true := h
        rw [Bool.or_eq_true] at h'
        rcases h' with h' | h'
        · exact ⟨v,List.mem_cons_self,Nat.eq_of_beq_eq_true e,(Nat.eq_of_beq_eq_true h').symm⟩
        · obtain ⟨w,hw,x⟩ := ih.mp h'
          exact ⟨w,List.mem_cons_of_mem _ hw,x⟩
      · rintro ⟨w,hw,x,y⟩
        show (Nat.beq j v.j || mem j (tab l i)) = true
        rw [Bool.or_eq_true]
        rcases List.mem_cons.mp hw with z | z
        · refine Or.inl ?_
          rw [← y,z]
          exact beq_self _
        · exact Or.inr (ih.mpr ⟨w,z,x,y⟩)
    | false =>
      have k : tab (v::l) i = tab l i :=
        congrArg (fun b : Bool => cond b (v.j::tab l i) (tab l i)) e
      rw [k]
      constructor
      · intro h
        obtain ⟨w,hw,x⟩ := ih.mp h
        exact ⟨w,List.mem_cons_of_mem _ hw,x⟩
      · rintro ⟨w,hw,x,y⟩
        rcases List.mem_cons.mp hw with z | z
        · rw [z] at x
          rw [x,beq_self] at e
          exact absurd e (by decide)
        · exact ih.mpr ⟨w,z,x,y⟩

def rows (P : Knot) (T : List Spot) : Nat → Nat → Bool
  | _, 0 => true
  | a, k+1 => row P T a && rows P T (a+1) k

theorem rows_get {P : Knot} {T : List Spot} (k : Nat) : ∀ a, rows P T a k = true →
    ∀ i, a ≤ i → i < a+k → row P T i = true := by
  induction k with
  | zero =>
    intro a _ i h1 h2
    omega
  | succ k ih =>
    intro a h i h1 h2
    have h' : (row P T a && rows P T (a+1) k) = true := h
    rw [Bool.and_eq_true] at h'
    by_cases e : i = a
    · rw [e]
      exact h'.1
    · exact ih (a+1) h'.2 i (by omega) (by omega)

theorem apart {P : Knot} {T : List Spot} (len : P.length = 330)
    (hr : ∀ i, i < 330 → row P T i = true) {i j : Nat} (hi : i < 330) (hj : j < 330)
    (ne : j ≠ i) (nn : j ≠ (i+1)%330) : d1 P i j ≠ 0 := by
  have g := row_get (hr i hi) j (by omega)
  unfold cell at g
  rw [Bool.and_eq_true,Bool.or_eq_true,Bool.or_eq_true,len] at g
  have e1 : dt (cr (vert P i) (vert P (i+1))) (vert P j) = d1 P i j := (det_dt _ _ _).symm
  rcases g.1 with (k | k) | k
  · exact absurd (Nat.eq_of_beq_eq_true k) ne
  · exact absurd (Nat.eq_of_beq_eq_true k) nn
  · rw [e1] at k
    exact off_ne k

theorem found {P : Knot} {T : List Spot} (len : P.length = 330)
    (hr : ∀ i, i < 330 → row P T i = true) {i j : Nat} (hi : i < 330) (hj : j < 330) :
    Sg P i j ↔ ∃ v, v ∈ T ∧ v.i = i ∧ v.j = j := by
  have g := row_get (hr i hi) j (by omega)
  unfold cell at g
  rw [Bool.and_eq_true] at g
  have k := g.2
  rw [← hit_sg,← mem_iff]
  cases e : hit (cr (vert P i) (vert P (i+1))) (vert P i) (vert P (i+1)) (vert P j)
      (vert P (j+1)) with
  | true =>
    rw [e] at k
    have k' : mem j (tab T i) = true := k
    exact ⟨fun _ => k',fun _ => rfl⟩
  | false =>
    rw [e] at k
    have k' : Bool.not (mem j (tab T i)) = true := k
    cases m : mem j (tab T i) with
    | true =>
      rw [m] at k'
      exact absurd k' (by decide)
    | false => exact Iff.rfl

/-! ## The spots -/

def look : List Spot → Nat → Nat → Nat
  | [], _, _ => 0
  | v::l, i, j => cond (Nat.beq v.i i && Nat.beq v.j j) v.m (look l i j)

def nm (T : List Spot) (i j : Nat) : Nat := if i < j then look T i j else look T j i

theorem nm_symm (T : List Spot) (i j : Nat) : nm T i j = nm T j i := by
  unfold nm
  by_cases h : i < j
  · have k : ¬j < i := by omega
    rw [ite_eq_left h,ite_eq_right k]
  · by_cases k : j < i
    · rw [ite_eq_right h,ite_eq_left k]
    · have e : i = j := by omega
      rw [e]

abbrev Each (P : Knot) (d : Diagram) (T : List Spot) (v : Spot) : Prop :=
  (v.i < 330 ∧ v.j < 330) ∧ (0 < v.m ∧ v.m ≤ crossings d) ∧ nm T v.i v.j = v.m ∧
  weight P v.i v.j ≠ weight P v.j v.i ∧
  v.o = decide (weight P v.i v.j < weight P v.j v.i) ∧
  (v.o = true → d.hands[v.m-1]? = some (if 0 < d2 P v.i v.j then (1 : Int) else (-1 : Int)))

abbrev Two (P : Knot) (v w : Spot) : Prop :=
  (v.m = w.m → (v.i = w.i ∧ v.j = w.j) ∨ (v.i = w.j ∧ v.j = w.i)) ∧
  (v.i = w.i → v.j ≠ w.j → d1 P v.j v.i*d2 P w.j v.i ≠ d1 P w.j v.i*d2 P v.j v.i)

abbrev Next (P : Knot) (v w : Spot) : Prop :=
  v.i < w.i ∨ (v.i = w.i ∧
    (d1 P v.j v.i).natAbs*(d2 P w.j v.i).natAbs < (d1 P w.j v.i).natAbs*(d2 P v.j v.i).natAbs)

def eachB (P : Knot) (d : Diagram) (T : List Spot) : Bool :=
  T.all (fun v => decide (Each P d T v))
def twoB (P : Knot) (T : List Spot) : Bool :=
  T.all (fun v => T.all (fun w => decide (Two P v w)))
def nextB (P : Knot) : List Spot → Bool
  | [] => true
  | v::l => l.all (fun w => decide (Next P v w)) && nextB P l

theorem next_pairs {P : Knot} (T : List Spot) (h : nextB P T = true) :
    T.Pairwise (Next P) := by
  induction T with
  | nil => exact List.Pairwise.nil
  | cons v l ih =>
    have h' : (l.all (fun w => decide (Next P v w)) && nextB P l) = true := h
    rw [Bool.and_eq_true] at h'
    refine List.pairwise_cons.mpr ⟨?_,ih h'.2⟩
    intro w hw
    exact of_decide_eq_true (List.all_eq_true.mp h'.1 w hw)

/-- All finite tests for one picture. -/
structure Tests (P : Knot) (d : Diagram) (T : List Spot) : Prop where
  len : P.length = 330
  rows : ∀ i, i < 330 → row P T i = true
  each : eachB P d T = true
  two : twoB P T = true
  next : nextB P T = true
  size : T.length = 2*crossings d
  word : d.visits = T.map (fun v => cond v.o (Int.ofNat v.m) (-Int.ofNat v.m))

theorem each_of {P : Knot} {d : Diagram} {T : List Spot} (t : Tests P d T) :
    ∀ v, v ∈ T → Each P d T v := fun v hv =>
  of_decide_eq_true (List.all_eq_true.mp t.each v hv)

theorem two_of {P : Knot} {d : Diagram} {T : List Spot} (t : Tests P d T) :
    ∀ v, v ∈ T → ∀ w, w ∈ T → Two P v w := fun v hv w hw =>
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp t.two v hv) w hw)

theorem cross_iff {P : Knot} {d : Diagram} {T : List Spot} (t : Tests P d T) (i j : Nat) :
    Crosses P i j ↔ ∃ v, v ∈ T ∧ v.i = i ∧ v.j = j := by
  have len := t.len
  constructor
  · intro h
    obtain ⟨hi,hj,s⟩ := (crosses_sg P i j).mp h
    exact (found t.len t.rows (by omega) (by omega)).mp s
  · rintro ⟨v,hv,x,y⟩
    obtain ⟨⟨hi,hj⟩,_⟩ := each_of t v hv
    rw [x] at hi
    rw [y] at hj
    exact (crosses_sg P i j).mpr ⟨by omega,by omega,
      (found t.len t.rows hi hj).mpr ⟨v,hv,x,y⟩⟩

theorem generic {P : Knot} {d : Diagram} {T : List Spot} (t : Tests P d T) : Generic P := by
  have len := t.len
  have turn : ∀ k, vert P (k%330) = vert P k := by
    intro k
    have e := vert_mod P k
    rw [len] at e
    exact e
  apply good_generic
  refine ⟨by omega,?_,?_,?_,?_⟩
  · intro i hi
    have z := apart t.len t.rows (i := i) (j := (i+1+1)%330) (by omega) (by omega)
      (by omega) (by omega)
    unfold d1 at z
    rw [turn] at z
    exact z
  · intro i hi j hj ne a b
    rw [len] at hi hj a b
    refine ⟨apart t.len t.rows hi hj (by omega) (by omega),?_⟩
    have z := apart t.len t.rows (i := i) (j := (j+1)%330) hi (by omega) (by omega) (by omega)
    unfold d1 at z
    rw [turn] at z
    exact z
  · intro i hi j hj s
    rw [len] at hi hj
    obtain ⟨v,hv,x,y⟩ := (found t.len t.rows hi hj).mp s
    obtain ⟨_,_,_,w,_⟩ := each_of t v hv
    rw [x,y] at w
    exact w
  · intro i hi j hj s k hk ne s'
    rw [len] at hi hj hk
    obtain ⟨v,hv,x,y⟩ := (found t.len t.rows hi hj).mp s
    obtain ⟨w,hw,x',y'⟩ := (found t.len t.rows hi hk).mp s'
    have z := (two_of t v hv w hw).2 (by omega) (by omega)
    rw [x,y,y'] at z
    exact z

theorem reads {P : Knot} {d : Diagram} {T : List Spot} (t : Tests P d T) : Reads P d := by
  have each := each_of t
  have two := two_of t
  have iff := cross_iff t
  have pairs := next_pairs T t.next
  have mine : ∀ v, v ∈ T → Crosses P v.i v.j := fun v hv => (iff v.i v.j).mpr ⟨v,hv,rfl,rfl⟩
  refine ⟨T.map (fun v => (v.i,v.j)),nm T,?_,?_,?_,nm_symm T,?_,?_,?_,?_,?_,?_⟩
  · have nd : (T.map (fun v => (v.i,v.j))).Pairwise (fun a b => a ≠ b) := by
      refine List.pairwise_map.mpr (pairs.imp ?_)
      intro v w h e
      have e1 : v.i = w.i := congrArg Prod.fst e
      have e2 : v.j = w.j := congrArg Prod.snd e
      rcases h with h | ⟨_,h⟩
      · omega
      · rw [e2] at h
        exact Nat.lt_irrefl _ h
    exact nd
  · intro s
    rw [List.mem_map]
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact mine v hv
    · intro h
      obtain ⟨v,hv,x,y⟩ := (iff _ _).mp h
      exact ⟨v,hv,Prod.ext x y⟩
  · refine List.pairwise_map.mpr (List.Pairwise.imp_of_mem ?_ pairs)
    intro v w hv hw h
    rcases h with h | ⟨e,h⟩
    · exact Or.inl h
    · have cw : Crosses P v.i w.j := by
        rw [e]
        exact mine w hw
      exact Or.inr ⟨e,(early_iff (mine v hv) cw).mpr h⟩
  · intro i j h
    obtain ⟨v,hv,rfl,rfl⟩ := (iff i j).mp h
    obtain ⟨_,m,n,_⟩ := each v hv
    rw [n]
    exact m
  · intro i j k l h h' e
    obtain ⟨v,hv,rfl,rfl⟩ := (iff i j).mp h
    obtain ⟨w,hw,rfl,rfl⟩ := (iff k l).mp h'
    rw [(each v hv).2.2.1,(each w hw).2.2.1] at e
    exact (two v hv w hw).1 e
  · rw [List.length_map]
    exact t.size
  · rw [t.word,List.length_map,List.length_map]
  · intro m s h
    rw [List.getElem?_map] at h
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
    have mem : v ∈ T := List.mem_iff_getElem?.mpr ⟨m,hv⟩
    obtain ⟨_,_,n,_,o,_⟩ := each v mem
    have vm : d.visits[m]? = some (cond v.o (Int.ofNat v.m) (-Int.ofNat v.m)) := by
      rw [t.word,List.getElem?_map,hv] <;> rfl
    constructor
    · intro ov
      have lt := ((over_iff P v.i v.j).mp ov).2
      have o1 : v.o = true := o.trans (decide_eq_true lt)
      rw [o1] at vm
      show d.visits[m]? = some (Int.ofNat (nm T v.i v.j))
      rw [n]
      exact vm
    · intro ov
      have lt := ((over_iff P v.j v.i).mp ov).2
      have o1 : v.o = false := o.trans (decide_eq_false (by omega))
      rw [o1] at vm
      show d.visits[m]? = some (-Int.ofNat (nm T v.i v.j))
      rw [n]
      exact vm
  · intro i j ov
    obtain ⟨cs,lt⟩ := (over_iff P i j).mp ov
    obtain ⟨v,hv,rfl,rfl⟩ := (iff i j).mp cs
    obtain ⟨_,_,n,_,o,hand⟩ := each v hv
    have hand := hand (o.trans (decide_eq_true lt))
    rw [n]
    constructor
    · intro pos
      rw [ite_eq_left ((positive_iff cs).mp pos)] at hand
      exact hand
    · intro neg
      have no := (positive_flip cs).mp neg
      rw [ite_eq_right (fun h => no ((positive_iff cs).mpr h))] at hand
      exact hand

#print axioms generic
#print axioms reads
end KT84.Picture
