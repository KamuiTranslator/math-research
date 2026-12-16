import KT84Three_K107b
import KT84Paint_K101

/- KT03 R27 K108b. First part of Paint: parity of counts, the number of
   visits before a point, and the bits at the four corners of a crossing.
   No arc of the sphere is crossed in this file. -/
namespace KT84.Tint
open H7.Raw H7.Raw.Local KT84.Surface KT84.Actual
open KamuiKnot.Sphere (faceNext)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

/-! ## 1. Parity of a count -/

def par {α : Type} (l : List α) (f : α → Bool) : Bool := decide (l.countP f % 2 = 1)

theorem par_nil {α : Type} (f : α → Bool) : par [] f = false := rfl

theorem par_cons {α : Type} (a : α) (l : List α) (f : α → Bool) :
    par (a::l) f = (f a != par l f) := by
  unfold par
  rw [List.countP_cons]
  cases f a with
  | false =>
    show decide ((l.countP f + 0) % 2 = 1) = (false != decide (l.countP f % 2 = 1))
    rw [Nat.add_zero]
    generalize decide (l.countP f % 2 = 1) = b
    cases b <;> rfl
  | true =>
    show decide ((l.countP f + 1) % 2 = 1) = (true != decide (l.countP f % 2 = 1))
    by_cases k : l.countP f % 2 = 1
    · have k' : ¬(l.countP f + 1) % 2 = 1 := by omega
      rw [decide_eq_true k,decide_eq_false k'] <;> rfl
    · have k' : (l.countP f + 1) % 2 = 1 := by omega
      rw [decide_eq_false k,decide_eq_true k'] <;> rfl

theorem par_congr {α : Type} {f g : α → Bool} : ∀ l : List α,
    (∀ a, a ∈ l → f a = g a) → par l f = par l g := by
  intro l
  induction l with
  | nil =>
    intro _
    rfl
  | cons a l ih =>
    intro h
    rw [par_cons,par_cons,h a (List.mem_cons.mpr (Or.inl rfl)),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem par_zero {α : Type} {f : α → Bool} (l : List α) (h : ∀ a, a ∈ l → f a = false) :
    par l f = false := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [par_cons,h a (List.mem_cons.mpr (Or.inl rfl)),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))] <;> rfl

theorem bool4 : ∀ a b c d : Bool, ((a != b) != (c != d)) = ((a != c) != (b != d)) := by
  decide

theorem par_add {α : Type} (l : List α) (f g : α → Bool) :
    par l (fun a => f a != g a) = (par l f != par l g) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e : par (a::l) (fun a => f a != g a) =
        ((f a != g a) != par l (fun a => f a != g a)) := par_cons a l _
    rw [e,ih,par_cons a l f,par_cons a l g]
    exact bool4 _ _ _ _

theorem par_and {α : Type} (l : List α) (c : Bool) (f : α → Bool) :
    par l (fun a => c && f a) = (c && par l f) := by
  cases c with
  | false => exact par_zero l (fun _ _ => rfl)
  | true => rfl

theorem par_append {α : Type} (l r : List α) (f : α → Bool) :
    par (l++r) f = (par l f != par r f) := by
  induction l with
  | nil =>
    show par r f = (false != par r f)
    generalize par r f = b
    cases b <;> rfl
  | cons a l ih =>
    have e : par (a::l ++ r) f = (f a != par (l++r) f) := par_cons a (l++r) f
    rw [e,ih,par_cons a l f]
    generalize f a = x
    generalize par l f = y
    generalize par r f = z
    revert x y z
    decide

theorem par_swap {α β : Type} (l : List α) (r : List β) (f : α → β → Bool) :
    par l (fun x => par r (f x)) = par r (fun y => par l (fun x => f x y)) := by
  induction l with
  | nil => exact (par_zero r (fun _ _ => rfl)).symm
  | cons a l ih =>
    have e : par (a::l) (fun x => par r (f x)) =
        (par r (f a) != par l (fun x => par r (f x))) := par_cons a l _
    have k : par r (fun y => par (a::l) (fun x => f x y)) =
        par r (fun y => f a y != par l (fun x => f x y)) :=
      par_congr r (fun y _ => par_cons a l _)
    rw [e,ih,k]
    exact (par_add r (f a) (fun y => par l (fun x => f x y))).symm

theorem par_map {α β : Type} (l : List α) (g : α → β) (f : β → Bool) :
    par (l.map g) f = par l (fun a => f (g a)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e : par (a::l) (fun a => f (g a)) = (f (g a) != par l (fun a => f (g a))) :=
      par_cons a l _
    rw [List.map_cons,par_cons,ih,e]

theorem par_last (n : Nat) (f : Nat → Bool) :
    par (List.range (n+1)) f = (par (List.range n) f != f n) := by
  rw [List.range_succ,par_append,par_cons,par_nil]
  generalize par (List.range n) f = x
  generalize f n = y
  revert x y
  decide

theorem par_steps (f : Nat → Bool) (n : Nat) :
    par (List.range n) (fun j => f j != f (j+1)) = (f 0 != f n) := by
  induction n with
  | zero =>
    show false = (f 0 != f 0)
    generalize f 0 = b
    cases b <;> rfl
  | succ n ih =>
    have e := par_last n (fun j => f j != f (j+1))
    rw [e,ih]
    show ((f 0 != f n) != (f n != f (n+1))) = (f 0 != f (n+1))
    generalize f 0 = x
    generalize f n = y
    generalize f (n+1) = z
    revert x y z
    decide

/-- Each unordered pair is counted twice. -/
theorem par_twice (f : Nat → Nat → Bool) (sym : ∀ x y, f x y = f y x)
    (own : ∀ x, f x x = false) (n : Nat) :
    par (List.range n) (fun x => par (List.range n) (f x)) = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e := par_last n (fun x => par (List.range (n+1)) (f x))
    have k : par (List.range n) (fun x => par (List.range (n+1)) (f x)) =
        par (List.range n) (fun x => par (List.range n) (f x) != f x n) :=
      par_congr _ (fun x _ => par_last n (f x))
    have a := par_add (List.range n) (fun x => par (List.range n) (f x)) (fun x => f x n)
    have b : par (List.range n) (fun x => f x n) = par (List.range n) (f n) :=
      par_congr _ (fun x _ => sym x n)
    rw [e,k,a,ih,b]
    show ((false != par (List.range n) (f n)) != par (List.range (n+1)) (f n)) = false
    rw [par_last n (f n),own n]
    generalize par (List.range n) (f n) = x
    cases x <;> rfl

theorem count_same {α : Type} [DecidableEq α] {l r : List α} {f : α → Bool} (nl : l.Nodup)
    (nr : r.Nodup) (h : ∀ x, f x = true → (x ∈ l ↔ x ∈ r)) : l.countP f = r.countP f := by
  rw [List.countP_eq_length_filter,List.countP_eq_length_filter]
  apply Nat.le_antisymm
  · apply fits (filter_nodup f nl)
    intro x hx
    obtain ⟨a,b⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨(h x b).mp a,b⟩
  · apply fits (filter_nodup f nr)
    intro x hx
    obtain ⟨a,b⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨(h x b).mpr a,b⟩

theorem par_same {α : Type} [DecidableEq α] {l r : List α} {f : α → Bool} (nl : l.Nodup)
    (nr : r.Nodup) (h : ∀ x, f x = true → (x ∈ l ↔ x ∈ r)) : par l f = par r f := by
  unfold par
  rw [count_same nl nr h]

theorem par_index {α : Type} (h : α → Bool) : ∀ (l : List α) (g : Nat → Bool),
    (∀ r s, l[r]? = some s → g r = h s) → par (List.range l.length) g = par l h := by
  intro l
  induction l with
  | nil =>
    intro _ _
    rfl
  | cons a l ih =>
    intro g k
    rw [List.length_cons,List.range_succ_eq_map,par_cons,par_map,par_cons,k 0 a rfl]
    have e := ih (fun r => g (r+1)) (fun r s hs => k (r+1) s hs)
    exact congrArg (fun b => h a != b) e

/-! ## 2. One crossing on an edge, by its numbers -/

def px (P : Knot) (j k : Nat) : Nat := (d2 P k j).natAbs
def py (P : Knot) (j k : Nat) : Nat := (d1 P k j).natAbs

theorem cross_pos {P : Knot} {j k : Nat} (cr : Crosses P j k) : 0 < px P j k ∧ 0 < py P j k := by
  have n := (signs_nonzero ((crosses_sg P j k).mp cr).2.2).2.2
  exact ⟨Int.natAbs_pos.mpr n.2,Int.natAbs_pos.mpr n.1⟩

theorem cross_hit {P : Knot} {j k : Nat} (cr : Crosses P j k) :
    Hit P j k (px P j k) (py P j k) (px P k j) (py P k j) := by
  unfold Hit
  rw [mix_line,mix_line]
  rcases ((crosses_sg P j k).mp cr).2.2 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩
  · have e1 : ((px P j k : Nat) : Int) = -d2 P k j := by
      unfold px
      omega
    have e2 : ((py P j k : Nat) : Int) = d1 P k j := by
      unfold py
      omega
    have e3 : ((px P k j : Nat) : Int) = d2 P j k := by
      unfold px
      omega
    have e4 : ((py P k j : Nat) : Int) = -d1 P j k := by
      unfold py
      omega
    rw [e1,e2,e3,e4]
    exact meet_line _ _ _ _
  · have e1 : ((px P j k : Nat) : Int) = d2 P k j := by
      unfold px
      omega
    have e2 : ((py P j k : Nat) : Int) = -d1 P k j := by
      unfold py
      omega
    have e3 : ((px P k j : Nat) : Int) = -d2 P j k := by
      unfold px
      omega
    have e4 : ((py P k j : Nat) : Int) = d1 P j k := by
      unfold py
      omega
    rw [e1,e2,e3,e4]
    exact meet_neg _ _ _ _

theorem ahead_line {e f p q a b : Nat} (he : 0 < e) (hq : 0 < q) (x : e*p = f*q) :
    f*a < b*e ↔ p*a < b*q := by
  have l : e*(p*a) = q*(f*a) := by
    calc e*(p*a) = (e*p)*a := by ac_rfl
      _ = (f*q)*a := by rw [x]
      _ = q*(f*a) := by ac_rfl
  have r : e*(b*q) = q*(b*e) := by ac_rfl
  have z1 : e*(p*a) < e*(b*q) ↔ p*a < b*q := Nat.mul_lt_mul_left he
  have z2 : q*(f*a) < q*(b*e) ↔ f*a < b*e := Nat.mul_lt_mul_left hq
  rw [l,r] at z1
  exact z2.symm.trans z1

/-- The crossing with k lies before the point (a,b) of edge i. -/
theorem ahead_at {P : Knot} {i k a b : Nat} (cr : Crosses P i k) :
    Ahead P i a b (i,k) ↔ py P i k*a < b*px P i k := by
  have pos := cross_pos cr
  constructor
  · rintro ⟨_,h | ⟨_,e,f,g,h,p,q,lt⟩⟩
    · exact absurd h (Nat.lt_irrefl i)
    · obtain ⟨pe,_,x⟩ := balance cr p q
      exact (ahead_line pe pos.1 x).mp lt
  · intro lt
    refine ⟨cr,Or.inr ⟨rfl,px P i k,py P i k,px P k i,py P k i,by omega,cross_hit cr,lt⟩⟩

theorem ahead_edge {P : Knot} {i a b : Nat} {s : Nat × Nat} (cs : Crosses P s.1 s.2) :
    Ahead P i a b s ↔ s.1 < i ∨ (s.1 = i ∧ py P i s.2*a < b*px P i s.2) := by
  obtain ⟨j,k⟩ := s
  have cs : Crosses P j k := cs
  constructor
  · intro h
    rcases h.2 with x | x
    · exact Or.inl x
    · have e : j = i := x.1
      rw [e] at cs h
      exact Or.inr ⟨e,(ahead_at cs).mp h⟩
  · rintro (x | ⟨e,x⟩)
    · exact ⟨cs,Or.inl x⟩
    · have e : j = i := e
      rw [e] at cs ⊢
      exact (ahead_at cs).mpr x

/-! ## 3. The number of visits before a point -/

theorem pairs_nodup (n : Nat) :
    ((List.range n).flatMap (fun i => (List.range n).map (fun j => (i,j)))).Nodup := by
  refine List.pairwise_flatMap.mpr ⟨?_,?_⟩
  · intro i _
    apply map_nodup List.nodup_range
    intro a _ b _ e
    exact congrArg Prod.snd e
  · refine List.Pairwise.imp ?_ (List.nodup_range : (List.range n).Nodup)
    intro a b ne x hx y hy e
    obtain ⟨_,_,ex⟩ := List.mem_map.mp hx
    obtain ⟨_,_,ey⟩ := List.mem_map.mp hy
    apply ne
    have e1 := congrArg Prod.fst ex
    have e2 := congrArg Prod.fst ey
    have e3 := congrArg Prod.fst e
    exact (e1.trans e3).trans e2.symm

theorem pairs_mem {n : Nat} {s : Nat × Nat} (h : s.1 < n) (h' : s.2 < n) :
    s ∈ (List.range n).flatMap (fun i => (List.range n).map (fun j => (i,j))) :=
  List.mem_flatMap.mpr ⟨s.1,List.mem_range.mpr h,
    List.mem_map.mpr ⟨s.2,List.mem_range.mpr h',rfl⟩⟩

section
variable {P : Knot} {d : Diagram} {t : List (Nat × Nat)} {n : Nat → Nat → Nat}

open Classical in
theorem place_trip (l : Log P d t n) (i a b : Nat) :
    place P i a b = t.countP (fun s => decide (Ahead P i a b s)) := by
  unfold place
  apply count_same (pairs_nodup _) l.nodup
  intro s h
  have c : Crosses P s.1 s.2 := (of_decide_eq_true h).1
  exact ⟨fun _ => (l.mem s).mpr c,fun _ => pairs_mem c.1 c.2.1⟩

theorem place_le (l : Log P d t n) (i a b : Nat) : place P i a b ≤ t.length := by
  rw [place_trip l]
  exact List.countP_le_length

theorem pair_in {α : Type} {r s : α → α → Prop} : ∀ l : List α, l.Pairwise r →
    (∀ a, a ∈ l → ∀ b, b ∈ l → r a b → s a b) → l.Pairwise s := by
  intro l
  induction l with
  | nil =>
    intro _ _
    exact List.Pairwise.nil
  | cons a l ih =>
    intro p h
    obtain ⟨p1,p2⟩ := List.pairwise_cons.mp p
    refine List.pairwise_cons.mpr ⟨?_,?_⟩
    · intro b hb
      exact h a (List.mem_cons.mpr (Or.inl rfl)) b (List.mem_cons_of_mem _ hb) (p1 b hb)
    · exact ih p2 (fun x hx y hy =>
        h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))

/-- A test that passes on an initial piece of the list. -/
theorem first_part {α : Type} (p : α → Bool) : ∀ l : List α,
    l.Pairwise (fun x y => p y = true → p x = true) →
    ∀ r s, l[r]? = some s → (p s = true ↔ r < l.countP p) := by
  intro l
  induction l with
  | nil =>
    intro _ r s hs
    simp at hs
  | cons x l ih =>
    intro q r s hs
    obtain ⟨q1,q2⟩ := List.pairwise_cons.mp q
    cases h : p x with
    | false =>
      have none' : ∀ y, y ∈ x::l → ¬p y = true := by
        intro y hy
        rcases List.mem_cons.mp hy with e | e
        · rw [e,h]
          decide
        · intro z
          rw [q1 y e z] at h
          exact absurd h (by decide)
      have z : (x::l).countP p = 0 := List.countP_eq_zero.mpr none'
      rw [z]
      constructor
      · intro k
        exact absurd k (none' s (List.mem_of_getElem? hs))
      · intro k
        omega
    | true =>
      have z : (x::l).countP p = l.countP p+1 := by
        rw [List.countP_cons,h] <;> rfl
      rw [z]
      cases r with
      | zero =>
        have e : x = s := Option.some.inj hs
        rw [← e,h]
        constructor
        · intro _
          omega
        · intro _
          rfl
      | succ r =>
        have hs' : l[r]? = some s := hs
        rw [ih q2 r s hs']
        constructor <;> intro k <;> omega

theorem ahead_back (gp : Generic P) {i a b : Nat} {s u : Nat × Nat} (cs : Crosses P s.1 s.2)
    (cu : Crosses P u.1 u.2) (h : Before P s u) (k : Ahead P i a b u) : Ahead P i a b s := by
  rw [ahead_edge cs]
  rcases h with x | ⟨x,y⟩
  · left
    rcases (ahead_edge cu).mp k with z | z
    · omega
    · have := z.1
      omega
  · rcases (ahead_edge cu).mp k with z | ⟨z,w⟩
    · left
      omega
    · right
      have e : s.1 = i := x.trans z
      refine ⟨e,?_⟩
      rw [e] at cs y
      rw [z] at cu
      have c1 := cross_pos cs
      have c2 := cross_pos cu
      have y' : py P i s.2*px P i u.2 < py P i u.2*px P i s.2 := (early_iff cs cu).mp y
      by_cases ha : 0 < a
      · exact rising c1.1 c2.1 ha y' w
      · have e0 : a = 0 := by omega
        rw [e0] at w ⊢
        have hb : 0 < b := by
          apply Nat.pos_of_ne_zero
          intro e1
          rw [e1] at w
          omega
        rw [Nat.mul_zero]
        exact Nat.mul_pos hb c1.1

theorem trip_at (l : Log P d t n) {r : Nat} {s : Nat × Nat} (hs : t[r]? = some s) :
    Crosses P s.1 s.2 := (l.mem s).mp (List.mem_of_getElem? hs)

/-- The visits before a point are the first ones of the trip. -/
theorem place_rank (gp : Generic P) (l : Log P d t n) {r i a b : Nat} {s : Nat × Nat}
    (hs : t[r]? = some s) : Ahead P i a b s ↔ r < place P i a b := by
  classical
  rw [place_trip l]
  have k := first_part (fun s => decide (Ahead P i a b s)) t
    (pair_in t l.sort (by
      intro x hx y hy h z
      exact decide_eq_true (ahead_back gp ((l.mem x).mp hx) ((l.mem y).mp hy) h
        (of_decide_eq_true z)))) r s hs
  have e : decide (Ahead P i a b s) = true ↔ Ahead P i a b s :=
    ⟨of_decide_eq_true,decide_eq_true⟩
  exact e.symm.trans k

/-- The number of visits before the crossing of j and k on edge j. -/
noncomputable def rank' (P : Knot) (j k : Nat) : Nat := place P j (px P j k) (py P j k)

theorem rank_at (gp : Generic P) (l : Log P d t n) {r j k : Nat} (hs : t[r]? = some (j,k)) :
    rank' P j k = r := by
  have cr : Crosses P j k := trip_at l hs
  have pr := place_rank gp l (i := j) (a := px P j k) (b := py P j k) hs
  rw [ahead_at cr] at pr
  have a : ¬r < rank' P j k := by
    intro h
    exact Nat.lt_irrefl _ (pr.mpr h)
  have b : ¬rank' P j k < r := by
    intro h
    have lim := place_lt hs
    obtain ⟨s,hs'⟩ : ∃ s, t[rank' P j k]? = some s :=
      ⟨_,List.getElem?_eq_getElem (by omega)⟩
    have be : Before P s (j,k) := at_lt (r := Before P) t l.sort _ _ _ _ h hs' hs
    have cs := trip_at l hs'
    have ah : Ahead P j (px P j k) (py P j k) s := by
      rw [ahead_edge cs]
      rcases be with x | ⟨x,y⟩
      · exact Or.inl x
      · have x : s.1 = j := x
        refine Or.inr ⟨x,?_⟩
        rw [x] at cs y
        exact (early_iff cs cr).mp y
    exact Nat.lt_irrefl _ ((place_rank gp l hs').mp ah)
  omega

theorem trip_find (l : Log P d t n) {j k : Nat} (cr : Crosses P j k) :
    ∃ r : Nat, t[r]? = some (j,k) := List.mem_iff_getElem?.mp ((l.mem (j,k)).mpr cr)

theorem par_piece (f : Nat → Bool) {a b n : Nat} (h : a ≤ b) (h' : b ≤ n) :
    par (List.range n) (fun r => decide (a ≤ r ∧ r < b) && (f r != f (r+1))) =
      (f a != f b) := by
  let c : Nat → Nat := fun r => if r < a then a else if r < b then r else b
  have low : ∀ r, r < a → c r = a := fun r hr => ite_eq_left hr
  have mid : ∀ r, ¬r < a → r < b → c r = r := by
    intro r h1 h2
    show (if r < a then a else if r < b then r else b) = r
    rw [ite_eq_right h1]
    exact ite_eq_left h2
  have top : ∀ r, ¬r < a → ¬r < b → c r = b := by
    intro r h1 h2
    show (if r < a then a else if r < b then r else b) = b
    rw [ite_eq_right h1]
    exact ite_eq_right h2
  have k := par_steps (fun r => f (c r)) n
  have c0 : c 0 = a := by
    by_cases x : 0 < a
    · exact low 0 x
    · by_cases y : 0 < b
      · rw [mid 0 x y]
        omega
      · rw [top 0 x y]
        omega
  have cn : c n = b := top n (by omega) (by omega)
  have k : par (List.range n) (fun r => f (c r) != f (c (r+1))) = (f (c 0) != f (c n)) := k
  rw [c0,cn] at k
  rw [← k]
  apply par_congr
  intro r _
  show (decide (a ≤ r ∧ r < b) && (f r != f (r+1))) = (f (c r) != f (c (r+1)))
  by_cases x : r < a
  · have e : c (r+1) = a := by
      by_cases y : r+1 < a
      · exact low _ y
      · by_cases z : r+1 < b
        · rw [mid _ y z]
          omega
        · rw [top _ y z]
          omega
    rw [low r x,e,decide_eq_false (show ¬(a ≤ r ∧ r < b) by omega)]
    generalize f a = u
    cases u <;> rfl
  · by_cases y : r < b
    · have e : c (r+1) = r+1 := by
        by_cases z : r+1 < b
        · exact mid _ (by omega) z
        · rw [top _ (by omega) z]
          omega
      rw [mid r x y,e,decide_eq_true (show a ≤ r ∧ r < b by omega)] <;> rfl
    · rw [top r x y,top (r+1) (by omega) (by omega),
        decide_eq_false (show ¬(a ≤ r ∧ r < b) by omega)]
      generalize f b = u
      cases u <;> rfl

open Classical in
/-- A function of the strand changes along edge j at the visits only. -/
theorem walk (gp : Generic P) (l : Log P d t n) (f : Nat → Bool) (j c e : Nat) :
    (f (place P j 1 0) != f (place P j c e)) =
      par (List.range P.length) (fun k =>
        decide (Crosses P j k ∧ py P j k*c < e*px P j k) &&
          (f (rank' P j k) != f (rank' P j k+1))) := by
  have zero : ∀ s : Nat × Nat, Crosses P s.1 s.2 → (Ahead P j 1 0 s ↔ s.1 < j) := by
    intro s cs
    rw [ahead_edge cs]
    constructor
    · rintro (x | ⟨_,x⟩)
      · exact x
      · omega
    · exact Or.inl
  have le : place P j 1 0 ≤ place P j c e := by
    apply Classical.byContradiction
    intro no
    have lim := place_le l j 1 0
    obtain ⟨s,hs⟩ : ∃ s, t[place P j c e]? = some s :=
      ⟨_,List.getElem?_eq_getElem (by omega)⟩
    have cs := trip_at l hs
    have a := (place_rank gp l (i := j) (a := 1) (b := 0) hs).mpr (by omega)
    have b : Ahead P j c e s := ⟨cs,Or.inl ((zero s cs).mp a)⟩
    exact Nat.lt_irrefl _ ((place_rank gp l hs).mp b)
  let h : Nat × Nat → Bool := fun s => decide (s.1 = j ∧ Ahead P j c e s) &&
    (f (rank' P s.1 s.2) != f (rank' P s.1 s.2+1))
  have A := par_piece f le (place_le l j c e)
  have B : par (List.range t.length) (fun r =>
      decide (place P j 1 0 ≤ r ∧ r < place P j c e) && (f r != f (r+1))) = par t h := by
    apply par_index
    intro r s hs
    have cs := trip_at l hs
    have e1 := place_rank gp l (i := j) (a := 1) (b := 0) hs
    have e2 := place_rank gp l (i := j) (a := c) (b := e) hs
    have e3 : rank' P s.1 s.2 = r := rank_at gp l hs
    show (decide (place P j 1 0 ≤ r ∧ r < place P j c e) && (f r != f (r+1))) =
      (decide (s.1 = j ∧ Ahead P j c e s) && (f (rank' P s.1 s.2) != f (rank' P s.1 s.2+1)))
    rw [e3]
    have e4 : (place P j 1 0 ≤ r ∧ r < place P j c e) ↔ (s.1 = j ∧ Ahead P j c e s) := by
      rw [zero s cs] at e1
      rw [← e2]
      constructor
      · rintro ⟨x,y⟩
        refine ⟨?_,y⟩
        rcases (ahead_edge cs).mp y with z | z
        · have := e1.mp z
          omega
        · exact z.1
      · rintro ⟨x,y⟩
        refine ⟨?_,y⟩
        apply Nat.not_lt.mp
        intro z
        have := e1.mpr z
        omega
    rw [decide_eq_decide.mpr e4]
  have C : par t h = par ((List.range P.length).map (fun k => (j,k))) h := by
    apply par_same l.nodup
    · apply map_nodup List.nodup_range
      intro a _ b _ e
      exact congrArg Prod.snd e
    · intro s hs
      have k : s.1 = j ∧ Ahead P j c e s :=
        of_decide_eq_true (Bool.and_eq_true_iff.mp hs).1
      have cs := k.2.1
      refine ⟨fun _ => ?_,fun _ => (l.mem s).mpr cs⟩
      exact List.mem_map.mpr ⟨s.2,List.mem_range.mpr cs.2.1,Prod.ext k.1.symm rfl⟩
  rw [← A,B,C,par_map]
  apply par_congr
  intro k _
  show (decide (j = j ∧ Ahead P j c e (j,k)) && (f (rank' P j k) != f (rank' P j k+1))) = _
  have e5 : (j = j ∧ Ahead P j c e (j,k)) ↔
      (Crosses P j k ∧ py P j k*c < e*px P j k) := by
    constructor
    · rintro ⟨_,x⟩
      have cs : Crosses P j k := x.1
      exact ⟨cs,(ahead_at cs).mp x⟩
    · rintro ⟨cs,x⟩
      exact ⟨rfl,(ahead_at cs).mpr x⟩
  rw [decide_eq_decide.mpr e5]

/-- The end of edge j is the start of the next one. -/
theorem place_next (l : Log P d t n) (j : Nat) : place P j 0 1 = place P (j+1) 1 0 := by
  classical
  rw [place_trip l,place_trip l]
  apply List.countP_congr
  intro s hs
  have cs := (l.mem s).mp hs
  have e : Ahead P j 0 1 s ↔ Ahead P (j+1) 1 0 s := by
    rw [ahead_edge cs,ahead_edge cs]
    constructor
    · rintro (x | ⟨x,_⟩)
      · left
        omega
      · left
        omega
    · rintro (x | ⟨_,x⟩)
      · by_cases y : s.1 < j
        · exact Or.inl y
        · have e : s.1 = j := by omega
          rw [e] at cs
          have p := cross_pos cs
          refine Or.inr ⟨e,?_⟩
          omega
      · omega
  constructor
  · intro h
    exact decide_eq_true (e.mp (of_decide_eq_true h))
  · intro h
    exact decide_eq_true (e.mpr (of_decide_eq_true h))

theorem place_first (l : Log P d t n) : place P 0 1 0 = 0 := by
  classical
  rw [place_trip l]
  apply List.countP_eq_zero.mpr
  intro s hs h
  have cs := (l.mem s).mp hs
  rcases (ahead_edge cs).mp (of_decide_eq_true h) with x | ⟨_,x⟩
  · omega
  · omega

theorem place_all (l : Log P d t n) : place P P.length 1 0 = 2*crossings d := by
  classical
  rw [place_trip l,← l.two]
  apply List.countP_eq_length.mpr
  intro s hs
  have cs := (l.mem s).mp hs
  exact decide_eq_true ((ahead_edge cs).mpr (Or.inl cs.1))

/-! ## 4. The turn at a crossing, from the reading alone -/

theorem find_only {k : Nat} {s : Bool} : ∀ (w : List KamuiKnot.Sphere.Visit) (i start : Nat),
    w[i]? = some ⟨k,s⟩ → (∀ j, w[j]? = some ⟨k,s⟩ → j = i) →
    segFindVisit k s w start = some (start+i) := by
  intro w
  induction w with
  | nil =>
    intro i start hit
    simp at hit
  | cons a w ih =>
    intro i start hit one
    cases i with
    | zero =>
      have eq : a = ⟨k,s⟩ := Option.some.inj hit
      simp [segFindVisit,eq,segVisitMatches]
    | succ i =>
      have miss : segVisitMatches k s a = false := by
        cases h : segVisitMatches k s a with
        | false => rfl
        | true =>
          have e : a = ⟨k,s⟩ := by
            obtain ⟨x,y⟩ := a
            simp [segVisitMatches] at h
            rw [h.1,h.2]
          have z := one 0 (congrArg some e)
          omega
      have hit' : w[i]? = some ⟨k,s⟩ := hit
      have k := ih i (start+1) hit' (by
        intro j hj
        have z := one (j+1) hj
        omega)
      rw [segFindVisit]
      simp only [miss,Bool.false_eq_true,ite_false,k]
      congr 1
      omega

theorem read_only {g : KamuiKnot.Sphere.Diagram} {k o u p : Nat} {h s : Bool}
    (atP : g.visits[p/2]? = some ⟨k,s⟩) (cw : g.cw[k-1]? = some h)
    (over : g.visits[o]? = some ⟨k,true⟩) (under : g.visits[u]? = some ⟨k,false⟩)
    (oo : ∀ j, g.visits[j]? = some ⟨k,true⟩ → j = o)
    (uu : ∀ j, g.visits[j]? = some ⟨k,false⟩ → j = u) :
    KamuiKnot.Sphere.LabelRotation.R g p = KamuiKnot.Sphere.LabelRotation.slot o u h p := by
  have ov := find_only g.visits o 0 over oo
  have un := find_only g.visits u 0 under uu
  simp [KamuiKnot.Sphere.LabelRotation.R,atP,cw,ov,un]

theorem mark_bit (gp : Generic P) (l : Log P d t n) {p : Nat} {s : Nat × Nat}
    (hs : t[p]? = some s) : ∃ b : Bool, (diagram d).visits[p]? = some ⟨n s.1 s.2,b⟩ ∧
      (b = true ↔ Over P s.1 s.2) := by
  have cs := trip_at l hs
  by_cases o : Over P s.1 s.2
  · exact ⟨true,over_mark ((l.read p s hs).1 o) (l.range _ _ cs).1,
      ⟨fun _ => o,fun _ => rfl⟩⟩
  · exact ⟨false,under_mark ((l.read p s hs).2 ((over_flip gp cs).mpr o)),
      ⟨fun z => absurd z (by decide),fun z => absurd z o⟩⟩

theorem mark_only (gp : Generic P) (l : Log P d t n) {p q N : Nat} {b : Bool}
    (hp : (diagram d).visits[p]? = some ⟨N,b⟩) (hq : (diagram d).visits[q]? = some ⟨N,b⟩) :
    q = p := by
  have len : (diagram d).visits.length = t.length := by
    show (d.visits.map (fun v =>
      (⟨v.natAbs,decide (0 < v)⟩ : KamuiKnot.Sphere.Visit))).length = t.length
    rw [List.length_map]
    exact l.len
  have lp := place_lt hp
  have lq := place_lt hq
  obtain ⟨s,hs⟩ : ∃ s, t[p]? = some s := ⟨_,List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨u,hu⟩ : ∃ u, t[q]? = some u := ⟨_,List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨b1,m1,o1⟩ := mark_bit gp l hs
  obtain ⟨b2,m2,o2⟩ := mark_bit gp l hu
  have e1 := Option.some.inj (m1.symm.trans hp)
  have e2 := Option.some.inj (m2.symm.trans hq)
  have n1 : n s.1 s.2 = N := congrArg KamuiKnot.Sphere.Visit.label e1
  have n2 : n u.1 u.2 = N := congrArg KamuiKnot.Sphere.Visit.label e2
  have w1 : b1 = b := congrArg KamuiKnot.Sphere.Visit.over e1
  have w2 : b2 = b := congrArg KamuiKnot.Sphere.Visit.over e2
  have cs := trip_at l hs
  have cu := trip_at l hu
  have same : s = u := by
    rcases (name_iff l cs cu).mp (n1.trans n2.symm) with ⟨x,y⟩ | ⟨x,y⟩
    · exact Prod.ext x y
    · exfalso
      rw [w1] at o1
      rw [w2] at o2
      rw [x,y] at o1
      have z := over_flip gp cu
      by_cases k : b = true
      · exact z.mp (o1.mp k) (o2.mp k)
      · exact k (o1.mpr (z.mpr (fun w => k (o2.mpr w))))
  rw [same] at hs
  have apart' : ∀ i j : Nat, i < j → t[i]? = some u → t[j]? = some u → False :=
    fun i j k h h' => (at_lt (r := fun x y : Nat × Nat => x ≠ y) t l.nodup i j u u k h h') rfl
  rcases Nat.lt_trichotomy p q with k | k | k
  · exact (apart' p q k hs hu).elim
  · exact k.symm
  · exact (apart' q p k hu hs).elim

/-- spin of K106b without the face table. -/
theorem turn_read (gp : Generic P) (l : Log P d t n) {s : Nat × Nat} {p p' : Nat}
    (cr : Crosses P s.1 s.2) (h : t[p]? = some s) (h' : t[p']? = some (s.2,s.1))
    (ne : p ≠ p') (x : Bool) (hx : x = true ↔ 0 < d2 P s.1 s.2) : Turns d p p' x := by
  intro u
  have pos := (l.range _ _ cr).1
  have sym := l.sym s.2 s.1
  have a := half_bit p u
  have b := half_bit p' u
  by_cases o : Over P s.1 s.2
  · have v := over_mark ((l.read p s h).1 o) pos
    have w0 : d.visits[p']? = some (-Int.ofNat (n s.2 s.1)) := (l.read p' (s.2,s.1) h').2 o
    rw [sym] at w0
    have w := under_mark w0
    have hh := l.hands _ _ o
    have c : (diagram d).cw[n s.1 s.2-1]? = some (!x) := by
      by_cases q : 0 < d2 P s.1 s.2
      · have e : x = true := hx.mpr q
        rw [e]
        exact hand_mark (hh.1 ((positive_iff cr).mpr q)) (by decide)
      · have e : x = false := by
          cases x with
          | false => rfl
          | true => exact absurd (hx.mp rfl) q
        rw [e]
        exact hand_mark (hh.2 ((positive_flip cr).mpr (fun z => q ((positive_iff cr).mp z))))
          (by decide)
    have v0 : (diagram d).visits[(2*p+u.toNat)/2]? = some ⟨n s.1 s.2,true⟩ := by
      rw [a]
      exact v
    have w1 : (diagram d).visits[(2*p'+u.toNat)/2]? = some ⟨n s.1 s.2,false⟩ := by
      rw [b]
      exact w
    have r := read_only (p := 2*p+u.toNat) v0 c v w (fun _ z => mark_only gp l v z)
      (fun _ z => mark_only gp l w z)
    have r' := read_only (p := 2*p'+u.toNat) w1 c v w (fun _ z => mark_only gp l v z)
      (fun _ z => mark_only gp l w z)
    obtain ⟨s1,s2⟩ := slot_bit ne (!x) u
    rw [Bool.not_not] at s1 s2
    exact ⟨r.trans s1,r'.trans s2⟩
  · have o' : Over P s.2 s.1 := (over_flip gp cr).mpr o
    have v := under_mark ((l.read p s h).2 o')
    have w0 : d.visits[p']? = some (Int.ofNat (n s.2 s.1)) := (l.read p' (s.2,s.1) h').1 o'
    rw [sym] at w0
    have w := over_mark w0 pos
    have hh := l.hands _ _ o'
    rw [sym] at hh
    have c : (diagram d).cw[n s.1 s.2-1]? = some x := by
      by_cases q : 0 < d2 P s.1 s.2
      · have e : x = true := hx.mpr q
        rw [e]
        exact hand_mark (hh.2 ((positive_iff cr).mpr q)) (by decide)
      · have e : x = false := by
          cases x with
          | false => rfl
          | true => exact absurd (hx.mp rfl) q
        rw [e]
        exact hand_mark (hh.1 ((positive_flip cr).mpr (fun z => q ((positive_iff cr).mp z))))
          (by decide)
    have v0 : (diagram d).visits[(2*p+u.toNat)/2]? = some ⟨n s.1 s.2,false⟩ := by
      rw [a]
      exact v
    have w1 : (diagram d).visits[(2*p'+u.toNat)/2]? = some ⟨n s.1 s.2,true⟩ := by
      rw [b]
      exact w
    have r := read_only (p := 2*p+u.toNat) v0 c w v (fun _ z => mark_only gp l w z)
      (fun _ z => mark_only gp l v z)
    have r' := read_only (p := 2*p'+u.toNat) w1 c w v (fun _ z => mark_only gp l w z)
      (fun _ z => mark_only gp l v z)
    obtain ⟨s1,s2⟩ := slot_bit (Ne.symm ne) x u
    have z1 : (u != !x) = (u == x) := by
      cases u <;> cases x <;> rfl
    have z2 : (u == !x) = (u != x) := by
      cases u <;> cases x <;> rfl
    rw [z1] at s1
    rw [z2] at s2
    exact ⟨r.trans s2,r'.trans s1⟩

/-! ## 5. The four corners of a crossing -/

theorem tint_out (m : Coat) (p : Nat) : m.tint (2*p+1) = m (p+1) true := by
  show (if (2*p+1)%2 = 1 then m ((2*p+1+1)/2) true else m ((2*p+1)/2) false) = m (p+1) true
  rw [ite_eq_left (show (2*p+1)%2 = 1 by omega),show (2*p+1+1)/2 = p+1 by omega]

theorem tint_in (m : Coat) (p : Nat) : m.tint (2*p) = m p false := by
  show (if (2*p)%2 = 1 then m ((2*p+1)/2) true else m ((2*p)/2) false) = m p false
  rw [ite_eq_right (show ¬(2*p)%2 = 1 by omega),show (2*p)/2 = p by omega]

/-- The dart across the edge, with its bit. -/
theorem across (l : Log P d t n) {m : Coat} (ev : Even d m) {p : Nat}
    (h : p < d.visits.length) :
    (∃ q, q < 2*d.visits.length ∧ KT84.Reverse.J d q = 2*p+1 ∧ m.tint q = m (p+1) false) ∧
    (∃ q, q < 2*d.visits.length ∧ KT84.Reverse.J d q = 2*p ∧ m.tint q = m p true) := by
  have size : d.visits.length = 2*crossings d := l.len.trans l.two
  constructor
  · by_cases k : p+1 < d.visits.length
    · exact ⟨2*(p+1),by omega,j_in k,tint_in m (p+1)⟩
    · refine ⟨0,by omega,?_,?_⟩
      · show (if 0%2 = 1 then (0+1)%(2*d.visits.length)
          else (0+2*d.visits.length-1)%(2*d.visits.length)) = 2*p+1
        rw [ite_eq_right (show ¬0%2 = 1 by omega),
          Nat.mod_eq_of_lt (show 0+2*d.visits.length-1 < 2*d.visits.length by omega)] <;>
          omega
      · have e : m.tint 0 = m 0 false := tint_in m 0
        rw [e,← ev.wrap false,show 2*crossings d = p+1 by omega]
  · cases p with
    | zero =>
      refine ⟨2*d.visits.length-1,by omega,?_,?_⟩
      · show (if (2*d.visits.length-1)%2 = 1 then
            (2*d.visits.length-1+1)%(2*d.visits.length)
          else (2*d.visits.length-1+2*d.visits.length-1)%(2*d.visits.length)) = 2*0
        rw [ite_eq_left (show (2*d.visits.length-1)%2 = 1 by omega),
          show 2*d.visits.length-1+1 = 2*d.visits.length by omega,Nat.mod_self] <;> rfl
      · have e := tint_out m (d.visits.length-1)
        rw [show 2*(d.visits.length-1)+1 = 2*d.visits.length-1 by omega,
          show d.visits.length-1+1 = 2*crossings d by omega,ev.wrap true] at e
        exact e
    | succ k => exact ⟨2*k+1,by omega,j_out h,tint_out m k⟩

theorem corner_of {m : Coat} (ev : Even d m) {q y z : Nat} {b : Bool}
    (h : q < 2*d.visits.length) (e : KT84.Reverse.J d q = y) (c : m.tint q = b)
    (r : KamuiKnot.Sphere.LabelRotation.R (diagram d) y = some z) : b = m.tint z := by
  rw [← c]
  apply ev.corner
  rw [KT84.InverseFamily.face_rule d q h,e]
  exact r

theorem corner_table : ∀ x a0 a1 b0 b1 a0' a1' b0' b1' : Bool,
    b0 = (if x = true then a0' else b1') → a1 = (if x = true then b1' else a0') →
    b0' = (if x = true then b1 else a0) → a1' = (if x = true then a0 else b1) →
    ((a0 != b0) = (if x = true then (a1' != a0') else (b1' != b0')) ∧
      (a1 != b1) = (if x = true then (b1' != b0') else (a1' != a0'))) ∧
      ((a1 != a0) != (b1 != b0)) = ((a1' != a0') != (b1' != b0')) := by
  decide +kernel

/-- Across a crossing one side of the strand changes by the wall on it. -/
theorem corners (l : Log P d t n) {m : Coat} (ev : Even d m) {p p' : Nat} {x : Bool}
    (hp : p < d.visits.length) (hp' : p' < d.visits.length) (T : Turns d p p' x) :
    (∀ s : Bool, (m p s != m (p+1) s) = wall m (if x = s then p'+1 else p')) ∧
    (wall m p != wall m (p+1)) = (wall m p' != wall m (p'+1)) := by
  obtain ⟨⟨q1,h1,e1,c1⟩,⟨q2,h2,e2,c2⟩⟩ := across l ev hp
  obtain ⟨⟨q3,h3,e3,c3⟩,⟨q4,h4,e4,c4⟩⟩ := across l ev hp'
  have r1 := corner_of ev h1 e1 c1 (T true).1
  have r2 := corner_of ev h2 e2 c2 (T false).1
  have r3 := corner_of ev h3 e3 c3 (T true).2
  have r4 := corner_of ev h4 e4 c4 (T false).2
  have o := tint_out m p
  have i := tint_in m p
  have o' := tint_out m p'
  have i' := tint_in m p'
  have u1 : m (p+1) false = (if x = true then m p' false else m (p'+1) true) := by
    cases x with
    | true => exact r1.trans i'
    | false => exact r1.trans o'
  have u2 : m p true = (if x = true then m (p'+1) true else m p' false) := by
    cases x with
    | true => exact r2.trans o'
    | false => exact r2.trans i'
  have u3 : m (p'+1) false = (if x = true then m (p+1) true else m p false) := by
    cases x with
    | true => exact r3.trans o
    | false => exact r3.trans i
  have u4 : m p' true = (if x = true then m p false else m (p+1) true) := by
    cases x with
    | true => exact r4.trans i
    | false => exact r4.trans o
  obtain ⟨⟨t1,t2⟩,t3⟩ := corner_table x _ _ _ _ _ _ _ _ u1 u2 u3 u4
  refine ⟨?_,t3⟩
  intro s
  cases x with
  | true =>
    cases s with
    | true => exact t2
    | false => exact t1
  | false =>
    cases s with
    | true => exact t2
    | false => exact t1

/-- The same for the visits (j,k) and (k,j). -/
theorem corners_at (gp : Generic P) (l : Log P d t n) {m : Coat} (ev : Even d m) {j k : Nat}
    (cr : Crosses P j k) :
    (∀ s : Bool, (m (rank' P j k) s != m (rank' P j k+1) s) =
      wall m (if decide (0 < d2 P j k) = s then rank' P k j+1 else rank' P k j)) ∧
    (wall m (rank' P j k) != wall m (rank' P j k+1)) =
      (wall m (rank' P k j) != wall m (rank' P k j+1)) := by
  obtain ⟨p,hp⟩ := trip_find l cr
  obtain ⟨p',hp'⟩ := trip_find l (crosses_symm cr)
  have ne : p ≠ p' := by
    intro z
    rw [z] at hp
    have e := Option.some.inj (hp.symm.trans hp')
    have e1 : j = k := congrArg Prod.fst e
    rw [e1] at cr
    exact not_self P k cr
  have T := turn_read (s := (j,k)) gp l cr hp hp' ne (decide (0 < d2 P j k))
    ⟨of_decide_eq_true,decide_eq_true⟩
  have len := l.len
  have lp := place_lt hp
  have lp' := place_lt hp'
  rw [rank_at gp l hp,rank_at gp l hp']
  exact corners l ev (by omega) (by omega) T

end

#print axioms par_twice
#print axioms walk
#print axioms corners_at
end KT84.Tint
