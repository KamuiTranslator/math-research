import KT84Near_K77b
import KT84Words_K80b
import KT84Drop_K81

/- KT03 R18 K82. I and II: from the two pictures to Down of their words.
   Edge i of P carries no crossing, so the old visits are those of P with
   shifted edge numbers, in the same order. The new visits are neighbours
   by one_quiet and two_quiet. -/
namespace KT84.Actual
open H7.Raw H7.Raw.Local KT84.Surface
set_option maxHeartbeats 4000000

/-! ## Sorted lists cut at a member -/

theorem split_at {α : Type} {r : α → α → Prop} {l : List α} {x : α} (hx : x ∈ l)
    (p : l.Pairwise r) (n : l.Nodup) : ∃ A B, l = A ++ x :: B ∧
      (∀ a, a ∈ A → r a x ∧ a ≠ x) ∧ (∀ b, b ∈ B → r x b ∧ b ≠ x) ∧
      A.Pairwise r ∧ A.Nodup ∧ B.Pairwise r ∧ B.Nodup := by
  induction l with
  | nil => cases hx
  | cons y t ih =>
    have p' := List.pairwise_cons.mp p
    have n' := List.nodup_cons.mp n
    by_cases eq : x = y
    · subst eq
      refine ⟨[],t,rfl,?_,?_,List.Pairwise.nil,List.Pairwise.nil,p'.2,n'.2⟩
      · intro a ha
        cases ha
      · intro b hb
        refine ⟨p'.1 b hb,?_⟩
        intro z
        rw [z] at hb
        exact n'.1 hb
    · have ht : x ∈ t := by
        rcases List.mem_cons.mp hx with k | k
        · exact absurd k eq
        · exact k
      obtain ⟨A,B,e,ha,hb,pa,na,pb,nb⟩ := ih ht p'.2 n'.2
      have sub : ∀ a, a ∈ A → a ∈ t := by
        intro a h
        rw [e]
        exact List.mem_append_left _ h
      refine ⟨y::A,B,by rw [e] <;> rfl,?_,hb,?_,?_,pb,nb⟩
      · intro a h
        rcases List.mem_cons.mp h with k | k
        · rw [k]
          exact ⟨p'.1 x ht,fun z => eq z.symm⟩
        · exact ha a k
      · exact List.pairwise_cons.mpr ⟨fun a h => p'.1 a (sub a h),pa⟩
      · exact List.nodup_cons.mpr ⟨fun h => n'.1 (sub y h),na⟩

/-- Two members with nothing between them stand next to each other. -/
theorem beside {α : Type} {r : α → α → Prop} {l : List α} {x y : α}
    (p : l.Pairwise r) (n : l.Nodup) (hx : x ∈ l) (hy : y ∈ l) (ne : x ≠ y)
    (gap : ∀ c, c ∈ l → c ≠ x → c ≠ y → ¬(r x c ∧ r c y) ∧ ¬(r y c ∧ r c x)) :
    (∃ A D, l = A ++ x :: y :: D ∧ r x y) ∨ (∃ A D, l = A ++ y :: x :: D ∧ r y x) := by
  obtain ⟨A,B,e,ha,hb,pa,na,pb,nb⟩ := split_at hx p n
  have inA : ∀ a, a ∈ A → a ∈ l := by
    intro a h
    rw [e]
    exact List.mem_append_left _ h
  have inB : ∀ a, a ∈ B → a ∈ l := by
    intro a h
    rw [e]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
  have hy' := hy
  rw [e] at hy'
  rcases List.mem_append.mp hy' with h | h
  · right
    obtain ⟨C,D,e2,hc,hd,_,_,_,_⟩ := split_at h pa na
    cases D with
    | nil => exact ⟨C,B,by rw [e,e2] <;> simp,(ha y h).1⟩
    | cons c D' =>
      exfalso
      have m : c ∈ c::D' := List.mem_cons.mpr (Or.inl rfl)
      have mA : c ∈ A := by
        rw [e2]
        exact List.mem_append_right _ (List.mem_cons_of_mem _ m)
      exact (gap c (inA c mA) (ha c mA).2 (hd c m).2).2 ⟨(hd c m).1,(ha c mA).1⟩
  · rcases List.mem_cons.mp h with k | h
    · exact absurd k.symm ne
    · left
      obtain ⟨C,D,e2,hc,hd,_,_,_,_⟩ := split_at h pb nb
      cases C with
      | nil => exact ⟨A,D,by rw [e,e2] <;> simp,(hb y h).1⟩
      | cons c C' =>
        exfalso
        have m : c ∈ c::C' := List.mem_cons.mpr (Or.inl rfl)
        have mB : c ∈ B := by
          rw [e2]
          exact List.mem_append_left _ m
        exact (gap c (inB c mB) (hb c mB).2 (hc c m).2).1 ⟨(hb c mB).1,(hc c m).1⟩

/-- A filter that removes exactly two neighbours. -/
theorem drop_two {α : Type} {f : α → Bool} {l A D : List α} {x y : α}
    (e : l = A ++ x :: y :: D) (n : l.Nodup) (nx : ¬f x = true) (ny : ¬f y = true)
    (keep : ∀ s, s ∈ l → s ≠ x → s ≠ y → f s = true) : l.filter f = A ++ D := by
  subst e
  have n' : (A ++ x :: y :: D).Pairwise (fun a b => a ≠ b) := n
  obtain ⟨_,pB,cross⟩ := List.pairwise_append.mp n'
  obtain ⟨hx,pC⟩ := List.pairwise_cons.mp pB
  obtain ⟨hy,_⟩ := List.pairwise_cons.mp pC
  have ka : A.filter f = A := by
    refine List.filter_eq_self.mpr ?_
    intro a ha
    exact keep a (List.mem_append_left _ ha) (cross a ha x (by simp)) (cross a ha y (by simp))
  have kd : D.filter f = D := by
    refine List.filter_eq_self.mpr ?_
    intro a ha
    refine keep a ?_ ?_ ?_
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha))
    · have z : x ≠ a := hx a (List.mem_cons_of_mem _ ha)
      exact Ne.symm z
    · have z : y ≠ a := hy a ha
      exact Ne.symm z
  rw [List.filter_append,List.filter_cons_of_neg nx,List.filter_cons_of_neg ny,ka,kd]

theorem map_sorted {α β : Type} {r : α → α → Prop} {s : β → β → Prop} {f : α → β}
    {l : List α} (p : l.Pairwise r)
    (h : ∀ a, a ∈ l → ∀ b, b ∈ l → r a b → s (f a) (f b)) : (l.map f).Pairwise s := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a t ih =>
    have p' := List.pairwise_cons.mp p
    rw [List.map_cons]
    refine List.pairwise_cons.mpr ⟨?_,ih p'.2 (fun x hx y hy =>
      h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
    intro b hb
    obtain ⟨c,hc,e⟩ := List.mem_map.mp hb
    rw [← e]
    exact h a (List.mem_cons.mpr (Or.inl rfl)) c (List.mem_cons_of_mem _ hc) (p'.1 c hc)

/-! ## Cutting the trip elsewhere -/

def Turned {α : Type} (l m : List α) : Prop := ∃ x y, l = x ++ y ∧ m = y ++ x

theorem turned_length {α : Type} {l m : List α} (h : Turned l m) : m.length = l.length := by
  obtain ⟨x,y,e,f⟩ := h
  rw [e,f,List.length_append,List.length_append,Nat.add_comm]

theorem turned_mem {α : Type} {l m : List α} (h : Turned l m) {a : α} (k : a ∈ m) :
    a ∈ l := by
  obtain ⟨x,y,e,f⟩ := h
  rw [f] at k
  rw [e]
  rcases List.mem_append.mp k with k | k
  · exact List.mem_append_right _ k
  · exact List.mem_append_left _ k

theorem turned_orbit {l m : List (Nat × Nat)} (h : Turned l m) (f : Nat × Nat → Visit) :
    Orbit (l.map f) (m.map f) := by
  obtain ⟨x,y,e,k⟩ := h
  rw [e,k,List.map_append,List.map_append]
  exact Orbit.cut _ _

/-! ## Old edges -/

theorem moved_ne {i j : Nat} (ne : j ≠ i) : moved i j ≠ i ∧ moved i j ≠ i+1 := by
  unfold moved
  split <;> omega

theorem moved_mono (i j k : Nat) : moved i j < moved i k ↔ j < k := by
  unfold moved
  split <;> split <;> omega

theorem moved_inj {i j k : Nat} (h : moved i j = moved i k) : j = k := by
  have a := moved_mono i j k
  have b := moved_mono i k j
  omega

theorem same_d {P Q : Knot} {i : Nat} {c : V3} (b : Bend P Q i c) {j k : Nat}
    (hj : j < P.length) (nj : j ≠ i) (hk : k < P.length) (nk : k ≠ i) :
    d1 Q (moved i j) (moved i k) = d1 P j k ∧
    d2 Q (moved i j) (moved i k) = d2 P j k := by
  obtain ⟨a1,a2⟩ := edge_moved b hj nj
  obtain ⟨b1,b2⟩ := edge_moved b hk nk
  unfold d1 d2
  rw [a1,a2,b1,b2]
  exact ⟨rfl,rfl⟩

theorem moved_lt {P Q : Knot} {i : Nat} {c : V3} (b : Bend P Q i c) {j : Nat}
    (hj : j < P.length) : moved i j < Q.length := by
  have l := bend_len b
  unfold moved
  split <;> omega

theorem cross_old {P Q : Knot} {i : Nat} {c : V3} (b : Bend P Q i c) {j k : Nat}
    (hj : j < P.length) (nj : j ≠ i) (hk : k < P.length) (nk : k ≠ i) :
    Crosses Q (moved i j) (moved i k) ↔ Crosses P j k := by
  obtain ⟨u1,u2⟩ := same_d b hj nj hk nk
  obtain ⟨v1,v2⟩ := same_d b hk nk hj nj
  constructor
  · intro h
    obtain ⟨_,_,s⟩ := (crosses_sg Q _ _).mp h
    refine (crosses_sg P j k).mpr ⟨hj,hk,?_⟩
    unfold Sg at s ⊢
    rw [u1,u2,v1,v2] at s
    exact s
  · intro h
    obtain ⟨_,_,s⟩ := (crosses_sg P j k).mp h
    refine (crosses_sg Q _ _).mpr ⟨moved_lt b hj,moved_lt b hk,?_⟩
    unfold Sg at s ⊢
    rw [u1,u2,v1,v2]
    exact s

theorem over_old {P Q : Knot} {i : Nat} {c : V3} (b : Bend P Q i c) {j k : Nat}
    (hj : j < P.length) (nj : j ≠ i) (hk : k < P.length) (nk : k ≠ i) :
    Over Q (moved i j) (moved i k) ↔ Over P j k := by
  obtain ⟨u1,u2⟩ := same_d b hj nj hk nk
  obtain ⟨v1,v2⟩ := same_d b hk nk hj nj
  have w1 : weight Q (moved i j) (moved i k) = weight P j k := by
    unfold weight
    rw [v1,v2]
  have w2 : weight Q (moved i k) (moved i j) = weight P k j := by
    unfold weight
    rw [u1,u2]
  rw [over_iff Q (moved i j) (moved i k),over_iff P j k,cross_old b hj nj hk nk,w1,w2]

theorem early_old {P Q : Knot} {i : Nat} {c : V3} (b : Bend P Q i c) {j k l : Nat}
    (hj : j < P.length) (nj : j ≠ i) (hk : k < P.length) (nk : k ≠ i)
    (hl : l < P.length) (nl : l ≠ i) (h : Earlier P j k l) :
    Earlier Q (moved i j) (moved i k) (moved i l) := by
  obtain ⟨a1,a2⟩ := edge_moved b hj nj
  obtain ⟨b1,b2⟩ := edge_moved b hk nk
  obtain ⟨c1,c2⟩ := edge_moved b hl nl
  obtain ⟨x,y,z,w,x',y',z',w',p,q,h1,h2,lt⟩ := h
  refine ⟨x,y,z,w,x',y',z',w',p,q,?_,?_,lt⟩
  · unfold Hit at h1 ⊢
    rw [a1,a2,b1,b2]
    exact h1
  · unfold Hit at h2 ⊢
    rw [a1,a2,c1,c2]
    exact h2

theorem tri_base (x y : Nat) (a c b : V3) : tri x 0 y a c b = mix x y a b := by
  simp [tri,mix,plus,smul]

/-- In I and in II the replaced edge has no crossing. -/
theorem bare {P : Knot} {i e : Nat} {c : V3} (only : ∀ j, Touch P i c j ↔ j = e)
    (no : ¬Crosses P i e) : ∀ k, ¬Crosses P i k := by
  intro k h
  have ne : k ≠ i := by
    intro z
    rw [z] at h
    exact not_self P i h
  obtain ⟨_,hk,⟨x,y,u,v,px,py,pu,pv,q⟩,_⟩ := id h
  have t : Touch P i c k := by
    refine ⟨hk,ne,u,v,x,0,y,by omega,?_,fun z => by omega⟩
    rw [tri_base]
    exact Eq.symm q
  rw [(only k).mp t] at h
  exact no h

/-! ## The old visits -/

def raised (i : Nat) (s : Nat × Nat) : Nat × Nat := (moved i s.1,moved i s.2)

def old (i : Nat) (s : Nat × Nat) : Bool :=
  decide (s.1 ≠ i ∧ s.1 ≠ i+1 ∧ s.2 ≠ i ∧ s.2 ≠ i+1)

theorem old_iff (i : Nat) (s : Nat × Nat) :
    old i s = true ↔ s.1 ≠ i ∧ s.1 ≠ i+1 ∧ s.2 ≠ i ∧ s.2 ≠ i+1 := by
  unfold old
  exact ⟨of_decide_eq_true,fun h => decide_eq_true h⟩

theorem old_ends {P : Knot} {d : Diagram} {t : List (Nat × Nat)} {n : Nat → Nat → Nat}
    {i : Nat} (l : Log P d t n) (free : ∀ k, ¬Crosses P i k) {s : Nat × Nat} (hs : s ∈ t) :
    Crosses P s.1 s.2 ∧ s.1 < P.length ∧ s.1 ≠ i ∧ s.2 < P.length ∧ s.2 ≠ i := by
  have cr := (l.mem s).mp hs
  refine ⟨cr,cr.1,?_,cr.2.1,?_⟩
  · intro z
    rw [z] at cr
    exact free _ cr
  · intro z
    rw [z] at cr
    exact free _ (crosses_symm cr)

theorem old_trip {P Q : Knot} {d e : Diagram} {i : Nat} {c : V3}
    {t t' : List (Nat × Nat)} {n n' : Nat → Nat → Nat} (b : Bend P Q i c)
    (free : ∀ k, ¬Crosses P i k) (l : Log P d t n) (l' : Log Q e t' n') :
    t.map (raised i) = t'.filter (old i) := by
  have up : ∀ s, s ∈ t → Crosses Q (raised i s).1 (raised i s).2 := by
    intro s hs
    obtain ⟨cr,h1,n1,h2,n2⟩ := old_ends l free hs
    exact (cross_old b h1 n1 h2 n2).mpr cr
  have left : ∀ x, x ∈ t.map (raised i) → Crosses Q x.1 x.2 := by
    intro x hx
    obtain ⟨s,hs,e⟩ := List.mem_map.mp hx
    rw [← e]
    exact up s hs
  refine sorted_unique (r := Before Q) ?_ (filter_nodup (old i) l'.nodup) ?_
    (List.Pairwise.filter (old i) l'.sort) ?_ ?_
  · refine map_nodup l.nodup ?_
    intro a _ c _ e
    have e1 : moved i a.1 = moved i c.1 := congrArg Prod.fst e
    have e2 : moved i a.2 = moved i c.2 := congrArg Prod.snd e
    exact Prod.ext (moved_inj e1) (moved_inj e2)
  · refine map_sorted l.sort ?_
    intro x hx y hy h
    obtain ⟨_,h1,n1,h2,n2⟩ := old_ends l free hx
    obtain ⟨_,k1,m1,k2,m2⟩ := old_ends l free hy
    rcases h with h | ⟨h,k⟩
    · exact Or.inl ((moved_mono i x.1 y.1).mpr h)
    · refine Or.inr ⟨?_,early_old b h1 n1 h2 n2 k2 m2 k⟩
      show moved i x.1 = moved i y.1
      rw [h]
  · intro x
    constructor
    · intro hx
      obtain ⟨s,hs,e⟩ := List.mem_map.mp hx
      obtain ⟨_,_,n1,_,n2⟩ := old_ends l free hs
      refine List.mem_filter.mpr ⟨(l'.mem x).mpr (left x hx),(old_iff i x).mpr ?_⟩
      rw [← e]
      exact ⟨(moved_ne n1).1,(moved_ne n1).2,(moved_ne n2).1,(moved_ne n2).2⟩
    · intro hx
      obtain ⟨hm,ho⟩ := List.mem_filter.mp hx
      obtain ⟨o1,o2,o3,o4⟩ := (old_iff i x).mp ho
      have cr := (l'.mem x).mp hm
      obtain ⟨j,hj,nj,ej⟩ := old_edge b cr.1 o1 o2
      obtain ⟨k,hk,nk,ek⟩ := old_edge b cr.2.1 o3 o4
      rw [ej,ek] at cr
      refine List.mem_map.mpr ⟨(j,k),(l.mem (j,k)).mpr ((cross_old b hj nj hk nk).mp cr),?_⟩
      exact Prod.ext ej.symm ek.symm
  · intro x hx y hy
    exact before_asym (left x hx) (left y hy)

/-! ## Letters -/

open Classical in
theorem letter_over {P : Knot} {n : Nat → Nat → Nat} {j k : Nat} (o : Over P j k) :
    letter P n (j,k) = ⟨n j k,true,decide (0 < d2 P j k)⟩ := by
  have e : letter P n (j,k) = ⟨n j k,decide (Over P j k),
      if Over P j k then decide (0 < d2 P j k) else decide (0 < d2 P k j)⟩ := rfl
  rw [e,ite_eq_left o,decide_eq_true o]

open Classical in
theorem letter_under {P : Knot} {n : Nat → Nat → Nat} {j k : Nat} (o : ¬Over P j k) :
    letter P n (j,k) = ⟨n j k,false,decide (0 < d2 P k j)⟩ := by
  have e : letter P n (j,k) = ⟨n j k,decide (Over P j k),
      if Over P j k then decide (0 < d2 P j k) else decide (0 < d2 P k j)⟩ := rfl
  rw [e,ite_eq_right o,decide_eq_false o]

/-- Both visits of one crossing. -/
theorem letter_mate {P : Knot} {n : Nat → Nat → Nat} {j k : Nat} (g : Generic P)
    (sym : ∀ i j, n i j = n j i) (cr : Crosses P j k) :
    ∃ p h, letter P n (j,k) = ⟨n j k,p,h⟩ ∧ letter P n (k,j) = ⟨n j k,!p,h⟩ := by
  by_cases o : Over P j k
  · have o' : ¬Over P k j := fun z => (over_flip g cr).mp z o
    refine ⟨true,decide (0 < d2 P j k),letter_over o,?_⟩
    rw [letter_under o',sym k j] <;> rfl
  · have o' : Over P k j := (over_flip g cr).mpr o
    refine ⟨false,decide (0 < d2 P k j),letter_under o,?_⟩
    rw [letter_over o',sym k j] <;> rfl

theorem flip_decide {a b : Prop} [Decidable a] [Decidable b] (h : a ↔ ¬b) :
    decide a = !decide b := by
  by_cases z : b
  · rw [decide_eq_true z,decide_eq_false (fun w => h.mp w z)] <;> rfl
  · rw [decide_eq_false z,decide_eq_true (h.mpr z)] <;> rfl

/-- A strand that crosses a c and c b has opposite signs there. -/
theorem lens_sides {Q : Knot} {i m : Nat} (cl : Crosses Q i m) (cr : Crosses Q (i+1) m) :
    (0 < d2 Q (i+1) m ↔ ¬0 < d2 Q i m) ∧ (0 < d2 Q m (i+1) ↔ ¬0 < d2 Q m i) := by
  have z : d1 Q m (i+1) = d2 Q m i := rfl
  rcases ((crosses_sg Q i m).mp cl).2.2 with ⟨a1,a2,a3,a4⟩ | ⟨a1,a2,a3,a4⟩ <;>
    rcases ((crosses_sg Q (i+1) m).mp cr).2.2 with ⟨b1,b2,b3,b4⟩ | ⟨b1,b2,b3,b4⟩
  · omega
  · constructor <;> constructor <;> intro h <;> omega
  · constructor <;> constructor <;> intro h <;> omega
  · omega

theorem lens_letters {Q : Knot} {n : Nat → Nat → Nat} {i m : Nat} (g : Generic Q)
    (sym : ∀ i j, n i j = n j i) (cl : Crosses Q i m) (cr : Crosses Q (i+1) m)
    (side : (Over Q i m ∧ Over Q (i+1) m) ∨ (Over Q m i ∧ Over Q m (i+1))) :
    ∃ p h, letter Q n (i,m) = ⟨n i m,p,h⟩ ∧
      letter Q n (i+1,m) = ⟨n (i+1) m,p,!h⟩ ∧
      letter Q n (m,i) = ⟨n i m,!p,h⟩ ∧
      letter Q n (m,i+1) = ⟨n (i+1) m,!p,!h⟩ := by
  obtain ⟨s1,s2⟩ := lens_sides cl cr
  rcases side with ⟨o1,o2⟩ | ⟨o1,o2⟩
  · have u1 : ¬Over Q m i := fun z => (over_flip g cl).mp z o1
    have u2 : ¬Over Q m (i+1) := fun z => (over_flip g cr).mp z o2
    refine ⟨true,decide (0 < d2 Q i m),letter_over o1,?_,?_,?_⟩
    · rw [letter_over o2,flip_decide s1]
    · rw [letter_under u1,sym m i] <;> rfl
    · rw [letter_under u2,sym m (i+1),flip_decide s1] <;> rfl
  · have u1 : ¬Over Q i m := (over_flip g cl).mp o1
    have u2 : ¬Over Q (i+1) m := (over_flip g cr).mp o2
    refine ⟨false,decide (0 < d2 Q m i),letter_under u1,?_,?_,?_⟩
    · rw [letter_under u2,flip_decide s2]
    · rw [letter_over o1,sym m i] <;> rfl
    · rw [letter_over o2,sym m (i+1),flip_decide s2] <;> rfl

/-- The old visits spell the word of d. -/
theorem old_word {P Q : Knot} {d e : Diagram} {i : Nat} {c : V3}
    {t t' : List (Nat × Nat)} {n n' : Nat → Nat → Nat} (gp : Generic P)
    (b : Bend P Q i c) (free : ∀ k, ¬Crosses P i k) (l : Log P d t n) (l' : Log Q e t' n') :
    Orbit (decode d) ((t'.filter (old i)).map (letter Q n')) := by
  rw [← old_trip b free l l',word gp l,List.map_map]
  have eq : t.map (letter Q n' ∘ raised i) = t.map (fun s =>
      (⟨n' (moved i s.1) (moved i s.2),(letter P n s).over,(letter P n s).hand⟩ : Visit)) := by
    apply List.map_congr_left
    intro s hs
    obtain ⟨cr,h1,n1,h2,n2⟩ := old_ends l free hs
    obtain ⟨j,k⟩ := s
    have h1 : j < P.length := h1
    have n1 : j ≠ i := n1
    have h2 : k < P.length := h2
    have n2 : k ≠ i := n2
    show letter Q n' (moved i j,moved i k) =
      ⟨n' (moved i j) (moved i k),(letter P n (j,k)).over,(letter P n (j,k)).hand⟩
    by_cases o : Over P j k
    · rw [letter_over ((over_old b h1 n1 h2 n2).mpr o),letter_over o,
        (same_d b h1 n1 h2 n2).2] <;> rfl
    · rw [letter_under (fun z => o ((over_old b h1 n1 h2 n2).mp z)),letter_under o,
        (same_d b h2 n2 h1 n1).2] <;> rfl
  rw [eq]
  refine pattern t (fun s => n s.1 s.2) (fun s => n' (moved i s.1) (moved i s.2))
    (fun s => (letter P n s).over) (fun s => (letter P n s).hand) ?_
  intro s hs u hu
  obtain ⟨cs,h1,n1,h2,n2⟩ := old_ends l free hs
  obtain ⟨cu,k1,m1,k2,m2⟩ := old_ends l free hu
  have es := (cross_old b h1 n1 h2 n2).mpr cs
  have eu := (cross_old b k1 m1 k2 m2).mpr cu
  have left := name_iff l cs cu
  have right := name_iff l' (s := (moved i s.1,moved i s.2)) (u := (moved i u.1,moved i u.2))
    es eu
  constructor
  · intro h
    apply right.mpr
    rcases left.mp h with ⟨x,y⟩ | ⟨x,y⟩
    · exact Or.inl ⟨congrArg (moved i) x,congrArg (moved i) y⟩
    · exact Or.inr ⟨congrArg (moved i) x,congrArg (moved i) y⟩
  · intro h
    apply left.mpr
    rcases right.mp h with ⟨x,y⟩ | ⟨x,y⟩
    · exact Or.inl ⟨moved_inj x,moved_inj y⟩
    · exact Or.inr ⟨moved_inj x,moved_inj y⟩

/-! ## Order -/

theorem after_at {P : Knot} {a b : Nat} {c : Nat × Nat} (h : Before P (a,b) c) :
    a < c.1 ∨ (a = c.1 ∧ Earlier P a b c.2) := h

theorem before_at {P : Knot} {a b : Nat} {c : Nat × Nat} (h : Before P c (a,b)) :
    c.1 < a ∨ (c.1 = a ∧ Earlier P c.1 c.2 b) := h

theorem early_asym {P : Knot} {i j k : Nat} (cj : Crosses P i j) (ck : Crosses P i k)
    (h : Earlier P i j k) : ¬Earlier P i k j := by
  intro z
  exact before_asym (s := (i,j)) (t := (i,k)) cj ck (Or.inr ⟨rfl,h⟩) (Or.inr ⟨rfl,z⟩)

/-! ## I -/

theorem loop_place {P Q : Knot} {i e : Nat} {c : V3} (b : Bend P Q i c)
    (he : e < P.length) (pre : (e+1)%P.length = i) :
    moved i e+1 = i ∨ (i = 0 ∧ moved i e+1 = Q.length) := by
  have l := bend_len b
  by_cases h : e+1 < P.length
  · rw [Nat.mod_eq_of_lt h] at pre
    left
    have m : moved i e = e := by
      unfold moved
      exact ite_eq_left (by omega)
    rw [m]
    exact pre
  · have k : e+1 = P.length := by omega
    rw [k,Nat.mod_self] at pre
    right
    have m : moved i e = e+1 := by
      unfold moved
      exact ite_eq_right (by omega)
    rw [m]
    omega

theorem one_cycle {Q : Knot} {t : List (Nat × Nat)} {i m : Nat}
    (mem : ∀ s, s ∈ t ↔ Crosses Q s.1 s.2) (sort : t.Pairwise (Before Q)) (nd : t.Nodup)
    (cr : Crosses Q (i+1) m) (none : ∀ k, ¬Crosses Q i k)
    (only : ∀ k, Crosses Q (i+1) k ↔ k = m)
    (last : ∀ k, Crosses Q m k → k ≠ i+1 → Earlier Q m k (i+1))
    (place : m+1 = i ∨ (i = 0 ∧ m+1 = Q.length)) :
    ∃ C, Turned t ((m,i+1) :: (i+1,m) :: C) ∧ Turned (t.filter (old i)) C := by
  have back := crosses_symm cr
  have hu : (m,i+1) ∈ t := (mem (m,i+1)).mpr back
  have hv : (i+1,m) ∈ t := (mem (i+1,m)).mpr cr
  have mi : m ≠ i+1 := by
    intro z
    rw [z] at cr
    exact not_self Q _ cr
  have ne : ((m,i+1) : Nat × Nat) ≠ (i+1,m) := fun z => mi (congrArg Prod.fst z)
  have nu : ¬old i (m,i+1) = true := fun z => ((old_iff i _).mp z).2.2.2 rfl
  have nv : ¬old i (i+1,m) = true := fun z => ((old_iff i _).mp z).2.1 rfl
  have atv : ∀ s, s ∈ t → s.1 = i+1 → s = (i+1,m) := by
    intro s hs z
    have k := (mem s).mp hs
    rw [z] at k
    exact Prod.ext z ((only _).mp k)
  have ati : ∀ s, s ∈ t → s.1 ≠ i := by
    intro s hs z
    have k := (mem s).mp hs
    rw [z] at k
    exact none _ k
  have stop1 : ∀ s, s ∈ t → s ≠ (m,i+1) → m = s.1 → ¬Earlier Q m (i+1) s.2 := by
    intro s hs n1 z
    have k := (mem s).mp hs
    rw [← z] at k
    have n2 : s.2 ≠ i+1 := fun w => n1 (Prod.ext z.symm w)
    exact early_asym k back (last _ k n2)
  have keep : ∀ s, s ∈ t → s ≠ (m,i+1) → s ≠ (i+1,m) → old i s = true := by
    intro s hs n1 n2
    have k := (mem s).mp hs
    refine (old_iff i s).mpr ⟨ati s hs,fun z => n2 (atv s hs z),?_,?_⟩
    · intro z
      rw [z] at k
      exact none _ (crosses_symm k)
    · intro z
      rw [z] at k
      exact n1 (Prod.ext ((only _).mp (crosses_symm k)) z)
  rcases place with place | ⟨i0,place⟩
  · have gap : ∀ c, c ∈ t → c ≠ (m,i+1) → c ≠ (i+1,m) →
        ¬(Before Q (m,i+1) c ∧ Before Q c (i+1,m)) ∧
        ¬(Before Q (i+1,m) c ∧ Before Q c (m,i+1)) := by
      intro c hc n1 n2
      have x1 := ati c hc
      have x2 : c.1 ≠ i+1 := fun z => n2 (atv c hc z)
      constructor
      · rintro ⟨a,b⟩
        rcases after_at a with a | ⟨a,w⟩
        · rcases before_at b with b | ⟨b,_⟩
          · omega
          · omega
        · exact stop1 c hc n1 a w
      · rintro ⟨a,b⟩
        rcases after_at a with a | ⟨a,_⟩ <;> rcases before_at b with b | ⟨b,_⟩ <;> omega
    rcases beside sort nd hu hv ne gap with ⟨A,D,eq,_⟩ | ⟨A,D,eq,bad⟩
    · refine ⟨D ++ A,⟨A,(m,i+1) :: (i+1,m) :: D,eq,rfl⟩,?_⟩
      exact ⟨A,D,drop_two eq nd nu nv keep,rfl⟩
    · exfalso
      rcases after_at bad with z | ⟨z,_⟩
      · have z' : i+1 < m := z
        omega
      · exact mi z.symm
  · obtain ⟨A,B,e1,ha,hb,_,_,pb,nb⟩ := split_at hv sort nd
    cases A with
    | cons a A' =>
      exfalso
      have ma : a ∈ a::A' := List.mem_cons.mpr (Or.inl rfl)
      have ht : a ∈ t := by
        rw [e1]
        exact List.mem_append_left _ ma
      have x1 := ati a ht
      have x2 : a.1 ≠ i+1 := fun z => (ha a ma).2 (atv a ht z)
      rcases before_at (ha a ma).1 with z | ⟨z,_⟩ <;> omega
    | nil =>
      have inB : ∀ s, s ∈ B → s ∈ t := by
        intro s hs
        rw [e1]
        exact List.mem_append_right _ (List.mem_cons_of_mem _ hs)
      have ub : (m,i+1) ∈ B := by
        have k := hu
        rw [e1] at k
        rcases List.mem_append.mp k with k | k
        · cases k
        · rcases List.mem_cons.mp k with k | k
          · exact absurd k ne
          · exact k
      obtain ⟨C,D,e2,hc,hd,_,_,_,_⟩ := split_at ub pb nb
      cases D with
      | cons a D' =>
        exfalso
        have ma : a ∈ a::D' := List.mem_cons.mpr (Or.inl rfl)
        have mb : a ∈ B := by
          rw [e2]
          exact List.mem_append_right _ (List.mem_cons_of_mem _ ma)
        have ht := inB a mb
        have lt : a.1 < Q.length := ((mem a).mp ht).1
        rcases after_at (hd a ma).1 with z | ⟨z,w⟩
        · omega
        · exact stop1 a ht (hd a ma).2 z w
      | nil =>
        have e3 : t = ((i+1,m) :: C) ++ [(m,i+1)] := by
          rw [e1,e2] <;> rfl
        have kc : C.filter (old i) = C := by
          refine List.filter_eq_self.mpr ?_
          intro s hs
          have mb : s ∈ B := by
            rw [e2]
            exact List.mem_append_left _ hs
          exact keep s (inB s mb) (hc s hs).2 (hb s mb).2
        have f : t.filter (old i) = C := by
          rw [e3,List.filter_append,List.filter_cons_of_neg nv,
            List.filter_cons_of_neg nu,kc] <;> simp
        refine ⟨C,⟨(i+1,m) :: C,[(m,i+1)],e3,rfl⟩,?_⟩
        exact ⟨[],C,f,(List.append_nil C).symm⟩

/-- OneDown of K72, with the size. The statement is OneLoop of K75b. -/
theorem one_loop : ∀ P Q d e, Generic P → Generic Q → One P Q → Reads P d → Reads Q e →
    Down e d ∧ crossings e = crossings d + 1 := by
  intro P Q d e gp gq one rd re
  obtain ⟨i,c,f,b,hf,pre,touch,cr⟩ := one
  obtain ⟨t,n,l⟩ := log_of rd
  obtain ⟨t',n',l'⟩ := log_of re
  obtain ⟨none,only,last⟩ := one_quiet gq b hf pre touch cr
  have apart : ¬Crosses P i f := by
    intro h
    have z : d1 P f i = 0 := by
      have w : vert P (f+1) = vert P i := by
        rw [← vert_mod P (f+1),pre]
      unfold d1
      rw [w]
      exact det_last _ _
    exact (signs_nonzero ((crosses_sg P i f).mp h).2.2).2.2.1 z
  have free := bare touch apart
  obtain ⟨C,turnT,turnF⟩ := one_cycle l'.mem l'.sort l'.nodup cr none only last
    (loop_place b hf pre)
  have back := crosses_symm cr
  obtain ⟨p,h,lu,lv⟩ := letter_mate (n := n') gq l'.sym back
  have orb := turned_orbit turnT (letter Q n')
  have eqw : (((moved i f,i+1) :: (i+1,moved i f) :: C).map (letter Q n')) =
      loopPair (n' (moved i f) (i+1)) p h ++ C.map (letter Q n') := by
    rw [List.map_cons,List.map_cons,lu,lv] <;> rfl
  have inT : ∀ s, s ∈ C → s ∈ t' := fun s hs =>
    (List.mem_filter.mp (turned_mem turnF hs)).1
  have clear : Clear (n' (moved i f) (i+1)) (n' (moved i f) (i+1))
      (C.map (letter Q n')) := by
    refine List.all_eq_true.mpr ?_
    intro v hv
    obtain ⟨s,hs,ev⟩ := List.mem_map.mp hv
    have cs := (l'.mem s).mp (inT s hs)
    have os := (old_iff i s).mp (List.mem_filter.mp (turned_mem turnF hs)).2
    have nm : v.name = n' s.1 s.2 := by
      rw [← ev] <;> rfl
    have far : v.name ≠ n' (moved i f) (i+1) := by
      intro z
      rw [nm] at z
      rcases l'.inj _ _ _ _ cs back z with ⟨_,y⟩ | ⟨x,_⟩
      · exact os.2.2.2 y
      · exact os.2.1 x
    exact decide_eq_true ⟨far,far⟩
  have bound : Bounded (loopPair (n' (moved i f) (i+1)) p h ++ C.map (letter Q n'))
      (crossings e) := by
    intro v hv
    rw [← eqw] at hv
    obtain ⟨s,hs,ev⟩ := List.mem_map.mp hv
    have cs := (l'.mem s).mp (turned_mem turnT hs)
    rw [← ev]
    exact (l'.range _ _ cs).2
  have len : C.length = 2*crossings d := by
    rw [turned_length turnF,← old_trip b free l l',List.length_map,l.two]
  have size : crossings e = crossings d + 1 := by
    have k := turned_length turnT
    rw [List.length_cons,List.length_cons,l'.two] at k
    omega
  refine ⟨?_,size⟩
  refine loop_down (c := C.map (letter Q n')) ?_ clear bound ?_ size ?_
  · rw [← eqw,word gq l']
    exact orb
  · exact Orbit.chain (old_word gp b free l l') (turned_orbit turnF (letter Q n'))
  · rw [List.length_map]
    exact len

theorem one_down : OneDown := fun P Q d e gp gq m rd re =>
  (one_loop P Q d e gp gq m rd re).1

/-! ## II -/

def strand (i m : Nat) (r : Bool) : List (Nat × Nat) :=
  if r then [(m,i+1),(m,i)] else [(m,i),(m,i+1)]

theorem two_cycle {Q : Knot} {t : List (Nat × Nat)} {i m : Nat}
    (mem : ∀ s, s ∈ t ↔ Crosses Q s.1 s.2) (sort : t.Pairwise (Before Q)) (nd : t.Nodup)
    (cl : Crosses Q i m) (cr : Crosses Q (i+1) m)
    (only0 : ∀ k, Crosses Q i k ↔ k = m) (only1 : ∀ k, Crosses Q (i+1) k ↔ k = m)
    (quiet : ∀ k, Crosses Q m k → k ≠ i → k ≠ i+1 →
      (Earlier Q m k i ∧ Earlier Q m k (i+1)) ∨
      (Earlier Q m i k ∧ Earlier Q m (i+1) k)) :
    ∃ B C r, Turned t ((i,m) :: (i+1,m) :: (B ++ (strand i m r ++ C))) ∧
      Turned (t.filter (old i)) (B ++ C) := by
  have bl := crosses_symm cl
  have br := crosses_symm cr
  have hu : (i,m) ∈ t := (mem (i,m)).mpr cl
  have hv : (i+1,m) ∈ t := (mem (i+1,m)).mpr cr
  have ha : (m,i) ∈ t := (mem (m,i)).mpr bl
  have hb : (m,i+1) ∈ t := (mem (m,i+1)).mpr br
  have m0 : m ≠ i := by
    intro z
    rw [z] at cl
    exact not_self Q _ cl
  have m1 : m ≠ i+1 := by
    intro z
    rw [z] at cr
    exact not_self Q _ cr
  have nuv : ((i,m) : Nat × Nat) ≠ (i+1,m) := by
    intro z
    have k : i = i+1 := congrArg Prod.fst z
    omega
  have nab : ((m,i) : Nat × Nat) ≠ (m,i+1) := by
    intro z
    have k : i = i+1 := congrArg Prod.snd z
    omega
  have nu : ¬old i (i,m) = true := fun z => ((old_iff i _).mp z).1 rfl
  have nv : ¬old i (i+1,m) = true := fun z => ((old_iff i _).mp z).2.1 rfl
  have na : ¬old i (m,i) = true := fun z => ((old_iff i _).mp z).2.2.1 rfl
  have nb : ¬old i (m,i+1) = true := fun z => ((old_iff i _).mp z).2.2.2 rfl
  have at0 : ∀ s, s ∈ t → s.1 = i → s = (i,m) := by
    intro s hs z
    have k := (mem s).mp hs
    rw [z] at k
    exact Prod.ext z ((only0 _).mp k)
  have at1 : ∀ s, s ∈ t → s.1 = i+1 → s = (i+1,m) := by
    intro s hs z
    have k := (mem s).mp hs
    rw [z] at k
    exact Prod.ext z ((only1 _).mp k)
  have keep : ∀ s, s ∈ t → s ≠ (i,m) → s ≠ (i+1,m) → s ≠ (m,i) → s ≠ (m,i+1) →
      old i s = true := by
    intro s hs n1 n2 n3 n4
    have k := (mem s).mp hs
    refine (old_iff i s).mpr ⟨fun z => n1 (at0 s hs z),fun z => n2 (at1 s hs z),?_,?_⟩
    · intro z
      rw [z] at k
      exact n3 (Prod.ext ((only0 _).mp (crosses_symm k)) z)
    · intro z
      rw [z] at k
      exact n4 (Prod.ext ((only1 _).mp (crosses_symm k)) z)
  have gap1 : ∀ c, c ∈ t → c ≠ (i,m) → c ≠ (i+1,m) →
      ¬(Before Q (i,m) c ∧ Before Q c (i+1,m)) ∧
      ¬(Before Q (i+1,m) c ∧ Before Q c (i,m)) := by
    intro c hc n1 n2
    have x1 : c.1 ≠ i := fun z => n1 (at0 c hc z)
    have x2 : c.1 ≠ i+1 := fun z => n2 (at1 c hc z)
    constructor
    · rintro ⟨a,b⟩
      rcases after_at a with a | ⟨a,_⟩ <;> rcases before_at b with b | ⟨b,_⟩ <;> omega
    · rintro ⟨a,b⟩
      rcases after_at a with a | ⟨a,_⟩ <;> rcases before_at b with b | ⟨b,_⟩ <;> omega
  have gap2 : ∀ c, c ∈ t → c ≠ (m,i) → c ≠ (m,i+1) →
      ¬(Before Q (m,i) c ∧ Before Q c (m,i+1)) ∧
      ¬(Before Q (m,i+1) c ∧ Before Q c (m,i)) := by
    intro c hc n1 n2
    have on : m = c.1 → Crosses Q m c.2 ∧ c.2 ≠ i ∧ c.2 ≠ i+1 := by
      intro z
      have k := (mem c).mp hc
      rw [← z] at k
      exact ⟨k,fun w => n1 (Prod.ext z.symm w),fun w => n2 (Prod.ext z.symm w)⟩
    constructor
    · rintro ⟨a,b⟩
      rcases after_at a with a | ⟨a,x⟩ <;> rcases before_at b with b | ⟨b,y⟩
      · omega
      · omega
      · omega
      · rw [b] at y
        obtain ⟨k,k0,k1⟩ := on a
        rcases quiet _ k k0 k1 with ⟨q,_⟩ | ⟨_,q⟩
        · exact early_asym k bl q x
        · exact early_asym k br y q
    · rintro ⟨a,b⟩
      rcases after_at a with a | ⟨a,x⟩ <;> rcases before_at b with b | ⟨b,y⟩
      · omega
      · omega
      · omega
      · rw [b] at y
        obtain ⟨k,k0,k1⟩ := on a
        rcases quiet _ k k0 k1 with ⟨_,q⟩ | ⟨q,_⟩
        · exact early_asym k br q x
        · exact early_asym k bl y q
  have main : ∃ A D, t = A ++ (i,m) :: (i+1,m) :: D := by
    rcases beside sort nd hu hv nuv gap1 with ⟨A,D,eq,_⟩ | ⟨_,_,_,bad⟩
    · exact ⟨A,D,eq⟩
    · exfalso
      rcases after_at bad with z | ⟨z,_⟩
      · have z' : i+1 < i := z
        omega
      · have z' : i+1 = i := z
        omega
  obtain ⟨A,D,eq⟩ := main
  have sort' := sort
  have nd' : t.Pairwise (fun a b => a ≠ b) := nd
  rw [eq] at sort' nd'
  obtain ⟨pA,pR,cross⟩ := List.pairwise_append.mp sort'
  obtain ⟨_,pR1⟩ := List.pairwise_cons.mp pR
  obtain ⟨afterV,pD⟩ := List.pairwise_cons.mp pR1
  obtain ⟨nA,nR,crossN⟩ := List.pairwise_append.mp nd'
  obtain ⟨farU,nR1⟩ := List.pairwise_cons.mp nR
  obtain ⟨farV,nD⟩ := List.pairwise_cons.mp nR1
  have inA : ∀ s, s ∈ A → s ∈ t := by
    intro s h
    rw [eq]
    exact List.mem_append_left _ h
  have inD : ∀ s, s ∈ D → s ∈ t := by
    intro s h
    rw [eq]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  have lowA : ∀ s, s ∈ A → s.1 < i := by
    intro s h
    have k := cross s h (i,m) (List.mem_cons.mpr (Or.inl rfl))
    have k' : s ≠ (i,m) := crossN s h (i,m) (List.mem_cons.mpr (Or.inl rfl))
    rcases before_at k with z | ⟨z,_⟩
    · exact z
    · exact absurd (at0 s (inA s h) z) k'
  have highD : ∀ s, s ∈ D → i+1 < s.1 := by
    intro s h
    have k := afterV s h
    have k' : ((i+1,m) : Nat × Nat) ≠ s := farV s h
    rcases after_at k with z | ⟨z,_⟩
    · exact z
    · exact absurd (at1 s (inD s h) z.symm) (Ne.symm k')
  have place : ∀ s, s ∈ t → (s.1 < i → s ∈ A) ∧ (i+1 < s.1 → s ∈ D) := by
    intro s hs
    rw [eq] at hs
    rcases List.mem_append.mp hs with h | h
    · have k := lowA s h
      exact ⟨fun _ => h,fun w => by omega⟩
    · rcases List.mem_cons.mp h with h | h
      · have k : s.1 = i := congrArg Prod.fst h
        exact ⟨fun w => by omega,fun w => by omega⟩
      · rcases List.mem_cons.mp h with h | h
        · have k : s.1 = i+1 := congrArg Prod.fst h
          exact ⟨fun w => by omega,fun w => by omega⟩
        · have k := highD s h
          exact ⟨fun w => by omega,fun _ => h⟩
  /- the second strand inside one sorted piece -/
  have inner : ∀ X : List (Nat × Nat), X.Pairwise (Before Q) → X.Nodup →
      (∀ s, s ∈ X → s ∈ t) → (∀ s, s ∈ X → s.1 ≠ i ∧ s.1 ≠ i+1) →
      (m,i) ∈ X → (m,i+1) ∈ X →
      ∃ B C r, X = B ++ (strand i m r ++ C) ∧ X.filter (old i) = B ++ C := by
    intro X pX nX sub out xa xb
    have kX : ∀ s, s ∈ X → s ≠ (m,i) → s ≠ (m,i+1) → old i s = true := by
      intro s h n3 n4
      refine keep s (sub s h) ?_ ?_ n3 n4
      · intro z
        exact (out s h).1 (congrArg Prod.fst z)
      · intro z
        exact (out s h).2 (congrArg Prod.fst z)
    rcases beside pX nX xa xb nab (fun c hc => gap2 c (sub c hc)) with
      ⟨B,C,e,_⟩ | ⟨B,C,e,_⟩
    · exact ⟨B,C,false,e,drop_two e nX na nb kX⟩
    · exact ⟨B,C,true,e,drop_two e nX nb na (fun s h x y => kX s h y x)⟩
  have split' : t.filter (old i) = A.filter (old i) ++ D.filter (old i) := by
    rw [eq,List.filter_append,List.filter_cons_of_neg nu,List.filter_cons_of_neg nv]
  by_cases lt : m < i
  · have xa := (place _ ha).1 lt
    have xb := (place _ hb).1 lt
    obtain ⟨B,C,r,e,f⟩ := inner A pA nA inA
      (fun s h => by have := lowA s h; omega) xa xb
    have kD : D.filter (old i) = D := by
      refine List.filter_eq_self.mpr ?_
      intro s h
      have hi := highD s h
      refine keep s (inD s h) ?_ ?_ ?_ ?_ <;> intro z
      · have k : s.1 = i := congrArg Prod.fst z
        omega
      · have k : s.1 = i+1 := congrArg Prod.fst z
        omega
      · have k : s.1 = m := congrArg Prod.fst z
        omega
      · have k : s.1 = m := congrArg Prod.fst z
        omega
    refine ⟨D ++ B,C,r,⟨A,(i,m) :: (i+1,m) :: D,eq,?_⟩,⟨B ++ C,D,?_,?_⟩⟩
    · rw [e] <;> simp [List.append_assoc]
    · rw [split',f,kD]
    · rw [List.append_assoc]
  · have gt : i+1 < m := by omega
    have xa := (place _ ha).2 gt
    have xb := (place _ hb).2 gt
    obtain ⟨B,C,r,e,f⟩ := inner D pD nD inD
      (fun s h => by have := highD s h; omega) xa xb
    have kA : A.filter (old i) = A := by
      refine List.filter_eq_self.mpr ?_
      intro s h
      have lo := lowA s h
      refine keep s (inA s h) ?_ ?_ ?_ ?_ <;> intro z
      · have k : s.1 = i := congrArg Prod.fst z
        omega
      · have k : s.1 = i+1 := congrArg Prod.fst z
        omega
      · have k : s.1 = m := congrArg Prod.fst z
        omega
      · have k : s.1 = m := congrArg Prod.fst z
        omega
    refine ⟨B,C ++ A,r,⟨A,(i,m) :: (i+1,m) :: D,eq,?_⟩,⟨A,B ++ C,?_,?_⟩⟩
    · rw [e] <;> simp [List.append_assoc]
    · rw [split',f,kA]
    · rw [List.append_assoc]

/-- TwoDown of K72, with the size. -/
theorem two_lens : ∀ P Q d e, Generic P → Generic Q → Two P Q → Reads P d → Reads Q e →
    Down e d ∧ crossings e = crossings d + 2 := by
  intro P Q d e gp gq two rd re
  obtain ⟨i,c,f,b,touch,apart,cl,cr,side⟩ := two
  obtain ⟨t,n,l⟩ := log_of rd
  obtain ⟨t',n',l'⟩ := log_of re
  obtain ⟨only0,only1,quiet⟩ := two_quiet gq b touch cl cr
  have free := bare touch apart
  obtain ⟨B,C,r,turnT,turnF⟩ := two_cycle l'.mem l'.sort l'.nodup cl cr only0 only1 quiet
  have m0 : moved i f ≠ i := by
    intro z
    rw [z] at cl
    exact not_self Q _ cl
  obtain ⟨p,h,lu,lv,la,lb⟩ := lens_letters (n := n') gq l'.sym cl cr side
  have orb := turned_orbit turnT (letter Q n')
  have eqs : (strand i (moved i f) r).map (letter Q n') =
      mates (n' i (moved i f)) (n' (i+1) (moved i f)) p h (!h) r := by
    cases r
    · show [letter Q n' (moved i f,i),letter Q n' (moved i f,i+1)] = _
      rw [la,lb] <;> rfl
    · show [letter Q n' (moved i f,i+1),letter Q n' (moved i f,i)] = _
      rw [la,lb] <;> rfl
  have eqw : (((i,moved i f) :: (i+1,moved i f) ::
      (B ++ (strand i (moved i f) r ++ C))).map (letter Q n')) =
      pair (n' i (moved i f)) (n' (i+1) (moved i f)) p h (!h) ++ B.map (letter Q n') ++
        mates (n' i (moved i f)) (n' (i+1) (moved i f)) p h (!h) r ++
        C.map (letter Q n') := by
    rw [List.map_cons,List.map_cons,List.map_append,List.map_append,eqs,lu,lv] <;>
      simp [pair,List.append_assoc]
  have diff : n' i (moved i f) ≠ n' (i+1) (moved i f) := by
    intro z
    rcases l'.inj _ _ _ _ cl cr z with ⟨x,_⟩ | ⟨x,_⟩
    · omega
    · exact m0 x.symm
  have clear : ∀ X : List (Nat × Nat), (∀ s, s ∈ X → s ∈ B ++ C) →
      Clear (n' i (moved i f)) (n' (i+1) (moved i f)) (X.map (letter Q n')) := by
    intro X sub
    refine List.all_eq_true.mpr ?_
    intro v hv
    obtain ⟨s,hs,ev⟩ := List.mem_map.mp hv
    have k := List.mem_filter.mp (turned_mem turnF (sub s hs))
    have cs := (l'.mem s).mp k.1
    have os := (old_iff i s).mp k.2
    have nm : v.name = n' s.1 s.2 := by
      rw [← ev] <;> rfl
    have far1 : v.name ≠ n' i (moved i f) := by
      intro z
      rw [nm] at z
      rcases l'.inj _ _ _ _ cs cl z with ⟨x,_⟩ | ⟨_,y⟩
      · exact os.1 x
      · exact os.2.2.1 y
    have far2 : v.name ≠ n' (i+1) (moved i f) := by
      intro z
      rw [nm] at z
      rcases l'.inj _ _ _ _ cs cr z with ⟨x,_⟩ | ⟨_,y⟩
      · exact os.2.1 x
      · exact os.2.2.2 y
    exact decide_eq_true ⟨far1,far2⟩
  have bound : Bounded (pair (n' i (moved i f)) (n' (i+1) (moved i f)) p h (!h) ++
      B.map (letter Q n') ++ mates (n' i (moved i f)) (n' (i+1) (moved i f)) p h (!h) r ++
      C.map (letter Q n')) (crossings e) := by
    intro v hv
    rw [← eqw] at hv
    obtain ⟨s,hs,ev⟩ := List.mem_map.mp hv
    have cs := (l'.mem s).mp (turned_mem turnT hs)
    rw [← ev]
    exact (l'.range _ _ cs).2
  have len : (B ++ C).length = 2*crossings d := by
    rw [turned_length turnF,← old_trip b free l l',List.length_map,l.two]
  have size : crossings e = crossings d + 2 := by
    have k := turned_length turnT
    have s : (strand i (moved i f) r).length = 2 := by
      cases r <;> rfl
    rw [List.length_append] at len
    rw [List.length_cons,List.length_cons,List.length_append,List.length_append,s,l'.two] at k
    omega
  refine ⟨?_,size⟩
  refine lens_down (b := B.map (letter Q n')) (c := C.map (letter Q n')) diff
    (clear B (fun s hs => List.mem_append_left _ hs))
    (clear C (fun s hs => List.mem_append_right _ hs)) ?_ bound ?_ size ?_
  · rw [← eqw,word gq l']
    exact orb
  · rw [← List.map_append]
    exact Orbit.chain (old_word gp b free l l') (turned_orbit turnF (letter Q n'))
  · rw [← List.map_append,List.length_map]
    exact len

theorem two_down : TwoDown := fun P Q d e gp gq m rd re =>
  (two_lens P Q d e gp gq m rd re).1

#print axioms old_trip
#print axioms one_cycle
#print axioms one_loop
#print axioms one_down
#print axioms two_cycle
#print axioms two_lens
#print axioms two_down
end KT84.Actual
