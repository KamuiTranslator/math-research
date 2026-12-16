import Std

/- KT03 R20 K87. A table of cycles of a partial map on the numbers below N.
   Exchanging the successors of two numbers a and b splits the cycle that
   contains both, or joins the two cycles that contain one each. Lists
   only; no diagram and no polygon. -/
namespace KT84.Swap
set_option maxHeartbeats 2000000

/-- From x through the list to y. -/
def Path (f : Nat → Option Nat) : Nat → List Nat → Nat → Prop
  | x, [], y => f x = some y
  | x, c::l, y => f x = some c ∧ Path f c l y

theorem path_split {f : Nat → Option Nat} {t y : Nat} {r : List Nat} (l : List Nat) :
    ∀ x, Path f x (l ++ t::r) y ↔ Path f x l t ∧ Path f t r y := by
  induction l with
  | nil => intro x; exact Iff.rfl
  | cons c l ih =>
    intro x
    show (f x = some c ∧ Path f c (l ++ t::r) y) ↔
      ((f x = some c ∧ Path f c l t) ∧ Path f t r y)
    rw [ih c]
    exact and_assoc.symm

theorem path_move {f g : Nat → Option Nat} {y : Nat} (l : List Nat) :
    ∀ x z, g z = f x → (∀ p, p ∈ l → g p = f p) → Path f x l y → Path g z l y := by
  induction l with
  | nil =>
    intro x z e _ h
    have k : f x = some y := h
    show g z = some y
    exact e.trans k
  | cons c l ih =>
    intro x z e agree h
    obtain ⟨h1,h2⟩ := h
    exact ⟨e.trans h1,ih c c (agree c (List.mem_cons.mpr (Or.inl rfl)))
      (fun p hp => agree p (List.mem_cons_of_mem _ hp)) h2⟩

theorem path_in {f : Nat → Option Nat} {S : Nat → Prop}
    (closed : ∀ p, S p → ∀ q, f p = some q → S q) {y : Nat} (l : List Nat) :
    ∀ x, S x → Path f x l y → ∀ p, p ∈ l → S p := by
  induction l with
  | nil => intro x _ _ p hp; cases hp
  | cons c l ih =>
    intro x sx h p hp
    obtain ⟨h1,h2⟩ := h
    have sc := closed x sx c h1
    rcases List.mem_cons.mp hp with e | e
    · exact e ▸ sc
    · exact ih c sc h2 p e

def Loop (f : Nat → Option Nat) (w : List Nat) : Prop :=
  ∃ a l, w = a::l ∧ Path f a l a

theorem mem_count {l m : List Nat} (e : ∀ p, l.count p = m.count p) {p : Nat}
    (h : p ∈ m) : p ∈ l := by
  apply List.count_pos_iff.mp
  rw [e p]
  exact List.count_pos_iff.mpr h

theorem loop_turn {f : Nat → Option Nat} {w : List Nat} {a : Nat} (h : Loop f w)
    (ha : a ∈ w) : ∃ l, Path f a l a ∧ ∀ p, (a::l).count p = w.count p := by
  obtain ⟨c,l,e,k⟩ := h
  rw [e] at ha
  rcases List.mem_cons.mp ha with i | i
  · refine ⟨l,?_,?_⟩
    · rw [i]
      exact k
    · intro p
      rw [i,e]
  · obtain ⟨u,v,j⟩ := List.append_of_mem i
    rw [j] at k
    obtain ⟨k1,k2⟩ := (path_split u c).mp k
    refine ⟨v ++ c::u,(path_split v a).mpr ⟨k2,k1⟩,?_⟩
    intro p
    rw [e,j]
    simp only [List.count_cons,List.count_append]
    omega

theorem loop_keep {f g : Nat → Option Nat} {w : List Nat} (h : Loop f w)
    (agree : ∀ p, p ∈ w → g p = f p) : Loop g w := by
  obtain ⟨a,l,e,k⟩ := h
  refine ⟨a,l,e,?_⟩
  exact path_move l a a (agree a (by rw [e]; exact List.mem_cons.mpr (Or.inl rfl)))
    (fun p hp => agree p (by rw [e]; exact List.mem_cons_of_mem _ hp)) k

/-- Every member of a cycle has its successor there. -/
theorem loop_next {f : Nat → Option Nat} {w : List Nat} {p : Nat} (h : Loop f w)
    (hp : p ∈ w) : ∃ q, f p = some q ∧ q ∈ w := by
  obtain ⟨l,k,c⟩ := loop_turn h hp
  have back : ∀ q, q ∈ p::l → q ∈ w := fun q hq => mem_count (fun x => (c x).symm) hq
  cases l with
  | nil =>
    have e : f p = some p := k
    exact ⟨p,e,hp⟩
  | cons q l =>
    obtain ⟨k1,_⟩ := k
    exact ⟨q,k1,back q (List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl rfl)))⟩

theorem loop_go {f : Nat → Option Nat} {w : List Nat} {p q : Nat} (h : Loop f w)
    (e : f p = some q) (hp : p ∈ w) : q ∈ w := by
  obtain ⟨r,k,hr⟩ := loop_next h hp
  have i : r = q := Option.some.inj (k.symm.trans e)
  exact i ▸ hr

theorem loop_in {f : Nat → Option Nat} {S : Nat → Prop}
    (closed : ∀ p, S p → ∀ q, f p = some q → S q) {w : List Nat} {a : Nat} (h : Loop f w)
    (ha : a ∈ w) (sa : S a) : ∀ p, p ∈ w → S p := by
  obtain ⟨l,k,c⟩ := loop_turn h ha
  intro p hp
  rcases List.mem_cons.mp (mem_count c hp) with e | e
  · exact e ▸ sa
  · exact path_in closed l a sa k p e

/-! ## Tables -/

structure Part (f : Nat → Option Nat) (N : Nat) (t : List (List Nat)) : Prop where
  loops : ∀ w, w ∈ t → Loop f w
  once : ∀ p, t.flatten.count p = if p < N then 1 else 0

theorem part_le {f : Nat → Option Nat} {N : Nat} {t : List (List Nat)} (P : Part f N t)
    (p : Nat) : t.flatten.count p ≤ 1 := by
  rw [P.once p]
  split <;> omega

theorem part_lt {f : Nat → Option Nat} {N : Nat} {t : List (List Nat)} (P : Part f N t)
    {w : List Nat} (hw : w ∈ t) {p : Nat} (hp : p ∈ w) : p < N := by
  have k : 0 < t.flatten.count p :=
    List.count_pos_iff.mpr (List.mem_flatten.mpr ⟨w,hw,hp⟩)
  rw [P.once p] at k
  by_cases h : p < N
  · exact h
  · simp [h] at k

theorem part_cover {f : Nat → Option Nat} {N : Nat} {t : List (List Nat)} (P : Part f N t)
    {p : Nat} (h : p < N) : ∃ w, w ∈ t ∧ p ∈ w := by
  have k : 0 < t.flatten.count p := by
    rw [P.once p]
    simp [h]
  obtain ⟨w,hw,hp⟩ := List.mem_flatten.mp (List.count_pos_iff.mp k)
  exact ⟨w,hw,hp⟩

theorem part_congr {f g : Nat → Option Nat} {N : Nat} {t : List (List Nat)}
    (P : Part f N t) (e : ∀ p, p < N → g p = f p) : Part g N t :=
  ⟨fun w hw => loop_keep (P.loops w hw) (fun p hp => e p (part_lt P hw hp)),P.once⟩

/-- A list that meets every cycle is at least as long as the table. -/
theorem budget (t : List (List Nat)) : ∀ s : List Nat, (∀ p, t.flatten.count p ≤ 1) →
    (∀ w, w ∈ t → ∃ x, x ∈ w ∧ x ∈ s) → t.length ≤ s.length := by
  induction t with
  | nil => intro s _ _; exact Nat.zero_le _
  | cons w t ih =>
    intro s one hit
    obtain ⟨x,hx,xs⟩ := hit w (List.mem_cons.mpr (Or.inl rfl))
    have total : ∀ p, w.count p+t.flatten.count p ≤ 1 := by
      intro p
      have k := one p
      rw [List.flatten_cons,List.count_append] at k
      exact k
    have rest : ∀ v, v ∈ t → ∃ y, y ∈ v ∧ y ∈ s.erase x := by
      intro v hv
      obtain ⟨y,hy,ys⟩ := hit v (List.mem_cons_of_mem _ hv)
      refine ⟨y,hy,(List.mem_erase_of_ne ?_).mpr ys⟩
      intro e
      have a := List.count_pos_iff.mpr hx
      have b := List.count_pos_iff.mpr (List.mem_flatten.mpr ⟨v,hv,hy⟩)
      rw [e] at b
      have c := total x
      omega
    have k := ih (s.erase x) (fun p => by have := total p; omega) rest
    rw [List.length_erase_of_mem xs] at k
    have l := List.length_pos_of_mem xs
    rw [List.length_cons]
    omega

theorem nodup_le {α : Type} [DecidableEq α] {l : List α} (n : l.Nodup) :
    ∀ m : List α, (∀ x, x ∈ l → x ∈ m) →
    l.length ≤ m.length := by
  induction l with
  | nil => intro m _; exact Nat.zero_le _
  | cons a l ih =>
    intro m sub
    obtain ⟨na,nl⟩ := List.nodup_cons.mp n
    have am := sub a (List.mem_cons.mpr (Or.inl rfl))
    have k := ih nl (m.erase a) (by
      intro x hx
      refine (List.mem_erase_of_ne ?_).mpr (sub x (List.mem_cons_of_mem _ hx))
      intro e
      exact na (e ▸ hx))
    rw [List.length_erase_of_mem am] at k
    have p := List.length_pos_of_mem am
    rw [List.length_cons]
    omega

/-! ## The exchange -/

def trade (f : Nat → Option Nat) (a b p : Nat) : Option Nat :=
  if p = a then f b else if p = b then f a else f p

theorem trade_a (f : Nat → Option Nat) (a b : Nat) : trade f a b a = f b := by
  simp [trade]

theorem trade_b (f : Nat → Option Nat) {a b : Nat} (ne : a ≠ b) : trade f a b b = f a := by
  have k : b ≠ a := fun e => ne e.symm
  simp [trade,k]

theorem trade_o (f : Nat → Option Nat) {a b p : Nat} (x : p ≠ a) (y : p ≠ b) :
    trade f a b p = f p := by
  simp [trade,x,y]

theorem twice {l m : List Nat} {p : Nat} (h : (l ++ m).count p ≤ 1) (a : p ∈ l)
    (b : p ∈ m) : False := by
  rw [List.count_append] at h
  have x := List.count_pos_iff.mpr a
  have y := List.count_pos_iff.mpr b
  omega

theorem gather (s u : List (List Nat)) (w : List Nat) (p : Nat) :
    (s ++ w::u).flatten.count p = w.count p+(s ++ u).flatten.count p := by
  simp only [List.flatten_append,List.flatten_cons,List.count_append]
  omega

theorem away {s u : List (List Nat)} {w : List Nat}
    (one : ∀ p, (s ++ w::u).flatten.count p ≤ 1) {p : Nat} (hp : p ∈ w)
    {v : List Nat} (hv : v ∈ s ++ u) : p ∉ v := by
  intro k
  have a := List.count_pos_iff.mpr hp
  have b := List.count_pos_iff.mpr (List.mem_flatten.mpr ⟨v,hv,k⟩)
  have c := one p
  rw [gather] at c
  omega

theorem among {s u : List (List Nat)} {v w : List Nat} (h : v ∈ s ++ w::u) :
    v = w ∨ v ∈ s ++ u := by
  rcases List.mem_append.mp h with k | k
  · exact Or.inr (List.mem_append.mpr (Or.inl k))
  · rcases List.mem_cons.mp k with e | e
    · exact Or.inl e
    · exact Or.inr (List.mem_append.mpr (Or.inr e))

theorem within {s u : List (List Nat)} {v w : List Nat} (h : v ∈ s ++ u) :
    v ∈ s ++ w::u := by
  rcases List.mem_append.mp h with k | k
  · exact List.mem_append.mpr (Or.inl k)
  · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ k))

theorem swap {f : Nat → Option Nat} {N : Nat} {t : List (List Nat)} (P : Part f N t)
    {a b : Nat} (ha : a < N) (hb : b < N) (ne : a ≠ b) :
    ∃ t', Part (trade f a b) N t' ∧
      ((t'.length = t.length+1 ∧ ∀ w, w ∈ t' → a ∈ w → b ∉ w) ∨
        (t'.length+1 = t.length ∧ (∀ w, w ∈ t → a ∈ w → b ∉ w) ∧
          ∃ w, w ∈ t' ∧ a ∈ w ∧ b ∈ w)) := by
  have ga := trade_a f a b
  have gb := trade_b f ne
  obtain ⟨w,hw,aw⟩ := part_cover P ha
  obtain ⟨s,u,et⟩ := List.append_of_mem hw
  have one : ∀ p, (s ++ w::u).flatten.count p ≤ 1 := fun p => et ▸ part_le P p
  have onew : ∀ p, w.count p ≤ 1 := by
    intro p
    have k := one p
    rw [gather] at k
    omega
  have rest : ∀ v, v ∈ s ++ u → Loop f v := by
    intro v hv
    exact P.loops v (by rw [et]; exact within hv)
  obtain ⟨l,k,cl⟩ := loop_turn (P.loops w hw) aw
  by_cases bw : b ∈ w
  · have bl : b ∈ l := by
      rcases List.mem_cons.mp (mem_count cl bw) with e | e
      · exact absurd e.symm ne
      · exact e
    obtain ⟨x,y,el⟩ := List.append_of_mem bl
    rw [el] at k cl
    obtain ⟨k1,k2⟩ := (path_split x a).mp k
    have cap : ∀ p, (a::(x ++ b::y)).count p ≤ 1 := by
      intro p
      rw [cl p]
      exact onew p
    have ax : a ∉ x := fun h =>
      twice (l := [a]) (m := x ++ b::y) (cap a) (List.mem_cons.mpr (Or.inl rfl))
        (List.mem_append.mpr (Or.inl h))
    have ay : a ∉ y := fun h =>
      twice (l := [a]) (m := x ++ b::y) (cap a) (List.mem_cons.mpr (Or.inl rfl))
        (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ h)))
    have bx : b ∉ x := fun h =>
      twice (l := a::x) (m := b::y) (cap b) (List.mem_cons_of_mem _ h)
        (List.mem_cons.mpr (Or.inl rfl))
    have again : ((a::x ++ [b]) ++ y).count b ≤ 1 := by
      have e : (a::x ++ [b]) ++ y = a::(x ++ b::y) := by simp
      rw [e]
      exact cap b
    have byy : b ∉ y := fun h =>
      twice again (List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))) h
    refine ⟨(a::y)::(b::x)::(s ++ u),⟨?_,?_⟩,Or.inl ⟨?_,?_⟩⟩
    · intro v hv
      rcases List.mem_cons.mp hv with e | hv
      · refine ⟨a,y,e,path_move y b a ga ?_ k2⟩
        intro p hp
        exact trade_o f (fun i => ay (i ▸ hp)) (fun i => byy (i ▸ hp))
      · rcases List.mem_cons.mp hv with e | hv
        · refine ⟨b,x,e,path_move x a b gb ?_ k1⟩
          intro p hp
          exact trade_o f (fun i => ax (i ▸ hp)) (fun i => bx (i ▸ hp))
        · apply loop_keep (rest v hv)
          intro p hp
          exact trade_o f (fun i => away one aw hv (i ▸ hp)) (fun i => away one bw hv (i ▸ hp))
    · intro p
      rw [← P.once p,et,gather]
      have c := cl p
      simp only [List.flatten_cons,List.count_append,List.count_cons] at c ⊢
      omega
    · rw [et]
      simp only [List.length_cons,List.length_append]
      omega
    · intro v hv av
      rcases List.mem_cons.mp hv with e | hv
      · rw [e]
        intro h
        rcases List.mem_cons.mp h with i | i
        · exact ne i.symm
        · exact byy i
      · rcases List.mem_cons.mp hv with e | hv
        · rw [e] at av
          rcases List.mem_cons.mp av with i | i
          · exact absurd i ne
          · exact absurd i ax
        · exact absurd av (away one aw hv)
  · obtain ⟨z,hz,bz⟩ := part_cover P hb
    rw [et] at hz
    have hz' : z ∈ s ++ u := by
      rcases among hz with e | e
      · rw [e] at bz
        exact absurd bz bw
      · exact e
    obtain ⟨s',u',e'⟩ := List.append_of_mem hz'
    obtain ⟨r,kr,cr⟩ := loop_turn (rest z hz') bz
    have two : ∀ p, (s' ++ z::u').flatten.count p ≤ 1 := by
      intro p
      have c := one p
      rw [gather,e'] at c
      omega
    have onez : ∀ p, z.count p ≤ 1 := by
      intro p
      have c := two p
      rw [gather] at c
      omega
    have az : a ∉ z := away one aw hz'
    have al : a ∉ l := fun h =>
      twice (l := [a]) (m := l) (show (a::l).count a ≤ 1 by rw [cl a]; exact onew a)
        (List.mem_cons.mpr (Or.inl rfl)) h
    have br : b ∉ r := fun h =>
      twice (l := [b]) (m := r) (show (b::r).count b ≤ 1 by rw [cr b]; exact onez b)
        (List.mem_cons.mpr (Or.inl rfl)) h
    have lw : ∀ p, p ∈ l → p ∈ w := fun p hp =>
      mem_count (fun q => (cl q).symm) (List.mem_cons_of_mem _ hp)
    have rz : ∀ p, p ∈ r → p ∈ z := fun p hp =>
      mem_count (fun q => (cr q).symm) (List.mem_cons_of_mem _ hp)
    have old : ∀ v, v ∈ s' ++ u' → v ∈ s ++ u := by
      intro v hv
      rw [e']
      exact within hv
    refine ⟨(a::(r ++ b::l))::(s' ++ u'),⟨?_,?_⟩,Or.inr ⟨?_,?_,?_⟩⟩
    · intro v hv
      rcases List.mem_cons.mp hv with e | hv
      · refine ⟨a,r ++ b::l,e,(path_split r a).mpr ⟨path_move r b a ga ?_ kr,
          path_move l a b gb ?_ k⟩⟩
        · intro p hp
          exact trade_o f (fun i => az (i ▸ rz p hp)) (fun i => br (i ▸ hp))
        · intro p hp
          exact trade_o f (fun i => al (i ▸ hp)) (fun i => bw (i ▸ lw p hp))
      · apply loop_keep (rest v (old v hv))
        intro p hp
        exact trade_o f (fun i => away one aw (old v hv) (i ▸ hp))
          (fun i => away two bz hv (i ▸ hp))
    · intro p
      rw [← P.once p,et,gather,e',gather]
      have c := cl p
      have d := cr p
      simp only [List.flatten_cons,List.count_append,List.count_cons] at c d ⊢
      omega
    · have le := congrArg List.length e'
      rw [et]
      simp only [List.length_cons,List.length_append] at le ⊢
      omega
    · intro v hv av
      rw [et] at hv
      rcases among hv with e | e
      · rw [e]
        exact bw
      · exact absurd av (away one aw e)
    · exact ⟨_,List.mem_cons.mpr (Or.inl rfl),List.mem_cons.mpr (Or.inl rfl),
        List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))⟩

#print axioms budget
#print axioms nodup_le
#print axioms swap
end KT84.Swap
