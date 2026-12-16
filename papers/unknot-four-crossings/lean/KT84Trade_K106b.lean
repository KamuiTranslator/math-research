import KT84Twin_K102
import KT84Slide_K96b

/- KT03 R26 K106b. Three pairs of neighbouring visits are exchanged. If the
   signs fit, the three edges bound a face triangle of the word and the new
   word is its output. Words, lists and positions only; the polygon enters
   through the order of the visits and four signs. -/
namespace KT84.Actual
open H7.Raw H7.Raw.Local KT84.Surface
open KT84.Kernel (triangle output)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

/-! ## 1. Rotation at the two visits of one crossing -/

theorem slot_bit {O U : Nat} (ne : O ≠ U) (h u : Bool) :
    KamuiKnot.Sphere.LabelRotation.slot O U h (2*O+u.toNat) =
      some (2*U+(u != !h).toNat) ∧
    KamuiKnot.Sphere.LabelRotation.slot O U h (2*U+u.toNat) =
      some (2*O+(u == !h).toNat) := by
  cases h with
  | false =>
    cases u with
    | false =>
      constructor
      · show KamuiKnot.Sphere.LabelRotation.slot O U false (2*O+0) = some (2*U+1)
        exact KT84.Uncurl.slot_f ne (by omega)
      · show KamuiKnot.Sphere.LabelRotation.slot O U false (2*U+0) = some (2*O+0)
        exact KT84.Uncurl.slot_f ne (by omega)
    | true =>
      constructor
      · show KamuiKnot.Sphere.LabelRotation.slot O U false (2*O+1) = some (2*U+0)
        exact KT84.Uncurl.slot_f ne (by omega)
      · show KamuiKnot.Sphere.LabelRotation.slot O U false (2*U+1) = some (2*O+1)
        exact KT84.Uncurl.slot_f ne (by omega)
  | true =>
    cases u with
    | false =>
      constructor
      · show KamuiKnot.Sphere.LabelRotation.slot O U true (2*O+0) = some (2*U+0)
        exact KT84.Uncurl.slot_t ne (by omega)
      · show KamuiKnot.Sphere.LabelRotation.slot O U true (2*U+0) = some (2*O+1)
        exact KT84.Uncurl.slot_t ne (by omega)
    | true =>
      constructor
      · show KamuiKnot.Sphere.LabelRotation.slot O U true (2*O+1) = some (2*U+1)
        exact KT84.Uncurl.slot_t ne (by omega)
      · show KamuiKnot.Sphere.LabelRotation.slot O U true (2*U+1) = some (2*O+0)
        exact KT84.Uncurl.slot_t ne (by omega)

theorem half_bit (p : Nat) (u : Bool) : (2*p+u.toNat)/2 = p := by
  cases u with
  | false =>
    show (2*p+0)/2 = p
    omega
  | true =>
    show (2*p+1)/2 = p
    omega

theorem bit_cap {p n : Nat} (h : p < n) (u : Bool) : 2*p+u.toNat < 2*n := by
  cases u with
  | false =>
    show 2*p+0 < 2*n
    omega
  | true =>
    show 2*p+1 < 2*n
    omega

theorem over_mark {d : Diagram} {p N : Nat} (h : d.visits[p]? = some (Int.ofNat N))
    (pos : 0 < N) : (diagram d).visits[p]? = some ⟨N,true⟩ := by
  show (d.visits.map (fun v => (⟨v.natAbs,decide (0 < v)⟩ : KamuiKnot.Sphere.Visit)))[p]? = _
  rw [List.getElem?_map,h]
  have k : decide ((0 : Int) < Int.ofNat N) = true := by
    apply decide_eq_true
    show (0 : Int) < ((N : Nat) : Int)
    omega
  exact congrArg (fun b => some (⟨N,b⟩ : KamuiKnot.Sphere.Visit)) k

theorem under_mark {d : Diagram} {p N : Nat} (h : d.visits[p]? = some (-Int.ofNat N)) :
    (diagram d).visits[p]? = some ⟨N,false⟩ := by
  show (d.visits.map (fun v => (⟨v.natAbs,decide (0 < v)⟩ : KamuiKnot.Sphere.Visit)))[p]? = _
  rw [List.getElem?_map,h]
  have k : decide ((0 : Int) < -Int.ofNat N) = false := by
    apply decide_eq_false
    show ¬(0 : Int) < -((N : Nat) : Int)
    omega
  have a : (-Int.ofNat N).natAbs = N := (Int.natAbs_neg _).trans rfl
  show some (⟨(-Int.ofNat N).natAbs,decide ((0 : Int) < -Int.ofNat N)⟩ :
    KamuiKnot.Sphere.Visit) = some ⟨N,false⟩
  rw [k,a]

theorem hand_mark {d : Diagram} {k : Nat} {h : Int} {b : Bool} (e : d.hands[k]? = some h)
    (hb : decide (h < 0) = b) : (diagram d).cw[k]? = some b := by
  show (d.hands.map (fun h => decide (h < 0)))[k]? = _
  rw [List.getElem?_map,e]
  exact congrArg some hb

/-- The turn at the visits s, at p, and (s.2,s.1), at p'. -/
theorem spin {P : Knot} {d : Diagram} {t : List (Nat × Nat)} {n : Nat → Nat → Nat}
    (gp : Generic P) (l : Log P d t n) (occ : KT84.LocalInventory.Occurs (diagram d))
    {s : Nat × Nat} {p p' : Nat} (cr : Crosses P s.1 s.2) (h : t[p]? = some s)
    (h' : t[p']? = some (s.2,s.1)) (ne : p ≠ p') (x : Bool)
    (hx : x = true ↔ 0 < d2 P s.1 s.2) (u : Bool) :
    KamuiKnot.Sphere.LabelRotation.R (diagram d) (2*p+u.toNat) =
      some (2*p'+(u != x).toNat) ∧
    KamuiKnot.Sphere.LabelRotation.R (diagram d) (2*p'+u.toNat) =
      some (2*p+(u == x).toNat) := by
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
    have w0 : (diagram d).visits[(2*p'+u.toNat)/2]? = some ⟨n s.1 s.2,false⟩ := by
      rw [b]
      exact w
    have r := KT84.LocalInventory.read (p := 2*p+u.toNat) occ v0 c v w
    have r' := KT84.LocalInventory.read (p := 2*p'+u.toNat) occ w0 c v w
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
    have w0 : (diagram d).visits[(2*p'+u.toNat)/2]? = some ⟨n s.1 s.2,true⟩ := by
      rw [b]
      exact w
    have r := KT84.LocalInventory.read (p := 2*p+u.toNat) occ v0 c w v
    have r' := KT84.LocalInventory.read (p := 2*p'+u.toNat) occ w0 c w v
    obtain ⟨s1,s2⟩ := slot_bit (Ne.symm ne) x u
    have z1 : (u != !x) = (u == x) := by
      cases u <;> cases x <;> rfl
    have z2 : (u == !x) = (u != x) := by
      cases u <;> cases x <;> rfl
    rw [z1] at s1
    rw [z2] at s2
    exact ⟨r.trans s2,r'.trans s1⟩

/-! ## 2. Two neighbouring places -/

/-- The places m and m' are neighbours, and s tells that m comes first. -/
structure Near2 (N m m' : Nat) (s : Bool) : Prop where
  lt : m < N
  lt' : m' < N
  up : s = true → m' = m+1
  down : s = false → m = m'+1

theorem j_out {d : Diagram} {m : Nat} (h : m+1 < d.visits.length) :
    KT84.Reverse.J d (2*m+1) = 2*(m+1) := by
  show (if (2*m+1)%2 = 1 then (2*m+1+1)%(2*d.visits.length)
    else (2*m+1+2*d.visits.length-1)%(2*d.visits.length)) = 2*(m+1)
  have a : (2*m+1+1)%(2*d.visits.length) = 2*m+1+1 := Nat.mod_eq_of_lt (by omega)
  rw [ite_eq_left (show (2*m+1)%2 = 1 by omega),a] <;> omega

theorem j_in {d : Diagram} {m : Nat} (h : m+1 < d.visits.length) :
    KT84.Reverse.J d (2*(m+1)) = 2*m+1 := by
  show (if (2*(m+1))%2 = 1 then (2*(m+1)+1)%(2*d.visits.length)
    else (2*(m+1)+2*d.visits.length-1)%(2*d.visits.length)) = 2*m+1
  have a : (2*m+1)%(2*d.visits.length) = 2*m+1 := Nat.mod_eq_of_lt (by omega)
  rw [ite_eq_right (show ¬(2*(m+1))%2 = 1 by omega),
    show 2*(m+1)+2*d.visits.length-1 = 2*m+1+2*d.visits.length by omega,
    Nat.add_mod_right,a]

theorem edge_out (N m : Nat) : KT84.Kernel.edgeAt N (2*m+1) = m := by
  show (if (2*m+1)%2 = 1 then (2*m+1)/2 else ((2*m+1)/2+N-1)%N) = m
  rw [ite_eq_left (show (2*m+1)%2 = 1 by omega)] <;> omega

theorem edge_in {N m : Nat} (h : m < N) : KT84.Kernel.edgeAt N (2*(m+1)) = m := by
  show (if (2*(m+1))%2 = 1 then (2*(m+1))/2 else ((2*(m+1))/2+N-1)%N) = m
  rw [ite_eq_right (show ¬(2*(m+1))%2 = 1 by omega),
    show (2*(m+1))/2+N-1 = m+N by omega,Nat.add_mod_right]
  exact Nat.mod_eq_of_lt h

theorem after_one {d : Diagram} {m : Nat} (h : m+1 < d.visits.length) :
    KT84.Kernel.after d m = m+1 := Nat.mod_eq_of_lt h

/-- The two inner darts and the edge between them. -/
theorem near_facts {d : Diagram} {m m' : Nat} {s : Bool}
    (b : Near2 d.visits.length m m' s) :
    KT84.Reverse.J d (2*m+s.toNat) = 2*m'+(!s).toNat ∧
    KT84.Reverse.J d (2*m'+(!s).toNat) = 2*m+s.toNat ∧
    ∃ e, KT84.Kernel.edgeAt d.visits.length (2*m+s.toNat) = e ∧
      KT84.Kernel.edgeAt d.visits.length (2*m'+(!s).toNat) = e ∧
      ((e = m ∧ KT84.Kernel.after d e = m') ∨ (e = m' ∧ KT84.Kernel.after d e = m)) := by
  have h := b.lt
  have h' := b.lt'
  cases s with
  | true =>
    have k := b.up rfl
    subst k
    rw [show (true).toNat = 1 from rfl,show (!true).toNat = 0 from rfl,Nat.add_zero]
    exact ⟨j_out h',j_in h',m,edge_out _ m,edge_in h,Or.inl ⟨rfl,after_one h'⟩⟩
  | false =>
    have k := b.down rfl
    subst k
    rw [show (false).toNat = 0 from rfl,show (!false).toNat = 1 from rfl,Nat.add_zero]
    exact ⟨j_in h,j_out h,m',edge_in h',edge_out _ m',Or.inr ⟨rfl,after_one h⟩⟩

def swap2 (m m' i : Nat) : Nat := if i = m then m' else if i = m' then m else i

theorem swap2_one (m m' : Nat) : swap2 m m' m = m' := by
  unfold swap2
  exact ite_eq_left (rfl : m = m)

theorem swap2_two (m m' : Nat) : swap2 m m' m' = m := by
  unfold swap2
  by_cases h : m' = m
  · rw [ite_eq_left h]
    exact h
  · rw [ite_eq_right h]
    exact ite_eq_left (rfl : m' = m')

theorem swap2_fix {m m' i : Nat} (h : i ≠ m) (h' : i ≠ m') : swap2 m m' i = i := by
  unfold swap2
  rw [ite_eq_right h,ite_eq_right h']

theorem exch_swap {d : Diagram} {e m m' : Nat}
    (h : (e = m ∧ KT84.Kernel.after d e = m') ∨ (e = m' ∧ KT84.Kernel.after d e = m))
    (i : Nat) : KT84.Kernel.exch d e i = swap2 m m' i := by
  unfold KT84.Kernel.exch
  rcases h with ⟨a,b⟩ | ⟨a,b⟩
  · rw [b,a] <;> rfl
  · rw [b,a]
    by_cases x : i = m
    · rw [x,swap2_one]
      by_cases y : m = m'
      · rw [ite_eq_left y]
        exact y
      · rw [ite_eq_right y]
        exact ite_eq_left (rfl : m = m)
    · by_cases y : i = m'
      · rw [y,swap2_two]
        exact ite_eq_left (rfl : m' = m')
      · rw [swap2_fix x y,ite_eq_right y,ite_eq_right x]

theorem swap2_comm {b b' c c' : Nat} (h1 : b ≠ c) (h2 : b ≠ c') (h3 : b' ≠ c)
    (h4 : b' ≠ c') (i : Nat) :
    swap2 b b' (swap2 c c' i) = swap2 c c' (swap2 b b' i) := by
  by_cases x : i = b
  · rw [x,swap2_fix h1 h2,swap2_one,swap2_fix h3 h4]
  by_cases x' : i = b'
  · rw [x',swap2_fix h3 h4,swap2_two,swap2_fix h1 h2]
  rw [swap2_fix x x']
  by_cases y : i = c
  · rw [y,swap2_one,swap2_fix (Ne.symm h2) (Ne.symm h4)]
  by_cases y' : i = c'
  · rw [y',swap2_two,swap2_fix (Ne.symm h1) (Ne.symm h3)]
  rw [swap2_fix y y',swap2_fix x x']

def level (d : Diagram) (i : Nat) : Nat := if KT84.Kernel.get d i > 0 then 1 else 0

theorem height_two {d : Diagram} {e m m' : Nat}
    (h : (e = m ∧ KT84.Kernel.after d e = m') ∨ (e = m' ∧ KT84.Kernel.after d e = m)) :
    KT84.Kernel.height d e = level d m+level d m' := by
  show level d e+level d (KT84.Kernel.after d e) = _
  rcases h with ⟨a,b⟩ | ⟨a,b⟩
  · rw [b,a]
  · rw [b,a,Nat.add_comm]

/-! ## 3. Six places -/

theorem nodup6 {α : Type} {a b c d e f : α} (h12 : a ≠ b) (h13 : a ≠ c) (h14 : a ≠ d)
    (h15 : a ≠ e) (h16 : a ≠ f) (h23 : b ≠ c) (h24 : b ≠ d) (h25 : b ≠ e) (h26 : b ≠ f)
    (h34 : c ≠ d) (h35 : c ≠ e) (h36 : c ≠ f) (h45 : d ≠ e) (h46 : d ≠ f)
    (h56 : e ≠ f) :
    [a,b,c,d,e,f].Nodup := by
  simp [h12,h13,h14,h15,h16,h23,h24,h25,h26,h34,h35,h36,h45,h46,h56]

structure Apart6 {α : Type} (a b c d e f : α) : Prop where
  h12 : a ≠ b
  h13 : a ≠ c
  h14 : a ≠ d
  h15 : a ≠ e
  h16 : a ≠ f
  h23 : b ≠ c
  h24 : b ≠ d
  h25 : b ≠ e
  h26 : b ≠ f
  h34 : c ≠ d
  h35 : c ≠ e
  h36 : c ≠ f
  h45 : d ≠ e
  h46 : d ≠ f
  h56 : e ≠ f

theorem apart_nodup {α : Type} {a b c d e f : α} (h : Apart6 a b c d e f) :
    [a,b,c,d,e,f].Nodup :=
  nodup6 h.h12 h.h13 h.h14 h.h15 h.h16 h.h23 h.h24 h.h25 h.h26 h.h34 h.h35 h.h36 h.h45
    h.h46 h.h56

/-- The second and the third pair exchanged. -/
theorem apart_turn {α : Type} {a b c d e f : α} (h : Apart6 a b c d e f) :
    Apart6 a b e f c d :=
  ⟨h.h12,h.h15,h.h16,h.h13,h.h14,h.h25,h.h26,h.h23,h.h24,h.h56,Ne.symm h.h35,
    Ne.symm h.h45,Ne.symm h.h36,Ne.symm h.h46,h.h34⟩

theorem apart_pairs {a a' b b' c c' e e' f f' g g' : Nat} (h : Apart6 a a' b b' c c')
    (h1 : (e = a ∧ e' = a') ∨ (e = a' ∧ e' = a))
    (h2 : (f = b ∧ f' = b') ∨ (f = b' ∧ f' = b))
    (h3 : (g = c ∧ g' = c') ∨ (g = c' ∧ g' = c)) : [e,e',f,f',g,g'].Nodup := by
  obtain ⟨h12,h13,h14,h15,h16,h23,h24,h25,h26,h34,h35,h36,h45,h46,h56⟩ := h
  rcases h1 with ⟨i,i'⟩ | ⟨i,i'⟩ <;> rcases h2 with ⟨j,j'⟩ | ⟨j,j'⟩ <;>
    rcases h3 with ⟨k,k'⟩ | ⟨k,k'⟩ <;> rw [i,i',j,j',k,k'] <;>
    apply nodup6 <;> first | assumption | (apply Ne.symm; assumption)

/-! ## 4. The face triangle -/

/-- Signs: the three edges run in one direction round a face. -/
theorem turns : ∀ x1 x2 x3 l : Bool,
    (((x2 == x3) == l) = ((!((x1 == x2) == l)) != x2) ∧
      (!((x1 == x3) == l)) = ((!((x2 == x3) == l)) == x3) ∧
      ((x1 == x2) == l) = (((x1 == x3) == l) == x1)) ∨
    (((x1 == x3) == l) = (((x1 == x2) == l) != x1) ∧
      (!((x2 == x3) == l)) = ((!((x1 == x3) == l)) != x3) ∧
      (!((x1 == x2) == l)) = (((x2 == x3) == l) == x2)) := by
  decide

theorem levels : ∀ o1 o2 o3 : Bool, ¬(o1 = true ∧ o3 = true ∧ o2 = false) →
    ¬(o2 = true ∧ o3 = false ∧ o1 = false) →
    (0 ∈ [o1.toNat+o2.toNat,(!o1).toNat+o3.toNat,(!o2).toNat+(!o3).toNat] ∧
      1 ∈ [o1.toNat+o2.toNat,(!o1).toNat+o3.toNat,(!o2).toNat+(!o3).toNat] ∧
      2 ∈ [o1.toNat+o2.toNat,(!o1).toNat+o3.toNat,(!o2).toNat+(!o3).toNat]) ∧
    (0 ∈ [o1.toNat+o2.toNat,(!o2).toNat+(!o3).toNat,(!o1).toNat+o3.toNat] ∧
      1 ∈ [o1.toNat+o2.toNat,(!o2).toNat+(!o3).toNat,(!o1).toNat+o3.toNat] ∧
      2 ∈ [o1.toNat+o2.toNat,(!o2).toNat+(!o3).toNat,(!o1).toNat+o3.toNat]) := by
  decide

theorem triangle_of {d : Diagram} {p q r e f g : Nat}
    (fp : KamuiKnot.Sphere.faceNext (diagram d) p = some q)
    (fq : KamuiKnot.Sphere.faceNext (diagram d) q = some r)
    (fr : KamuiKnot.Sphere.faceNext (diagram d) r = some p)
    (ep : KT84.Kernel.edgeAt d.visits.length p = e)
    (eq : KT84.Kernel.edgeAt d.visits.length q = f)
    (er : KT84.Kernel.edgeAt d.visits.length r = g)
    (l1 : (KT84.Kernel.get d (p/2)).natAbs ≠ (KT84.Kernel.get d (q/2)).natAbs)
    (l2 : (KT84.Kernel.get d (p/2)).natAbs ≠ (KT84.Kernel.get d (r/2)).natAbs)
    (l3 : (KT84.Kernel.get d (q/2)).natAbs ≠ (KT84.Kernel.get d (r/2)).natAbs)
    (free : [e,KT84.Kernel.after d e,f,KT84.Kernel.after d f,g,
      KT84.Kernel.after d g].Nodup)
    (lev : 0 ∈ [KT84.Kernel.height d e,KT84.Kernel.height d f,KT84.Kernel.height d g] ∧
      1 ∈ [KT84.Kernel.height d e,KT84.Kernel.height d f,KT84.Kernel.height d g] ∧
      2 ∈ [KT84.Kernel.height d e,KT84.Kernel.height d f,KT84.Kernel.height d g]) :
    triangle d p q r = true := by
  have three' : ∀ {x y z : Nat}, x ≠ y → x ≠ z → y ≠ z → [x,y,z].Nodup := by
    intro x y z h1 h2 h3
    simp [h1,h2,h3]
  have nd : [p,q,r].Nodup := by
    apply three'
    · intro z
      rw [z] at l1
      exact l1 rfl
    · intro z
      rw [z] at l2
      exact l2 rfl
    · intro z
      rw [z] at l3
      exact l3 rfl
  rw [← ep,← eq,← er] at free lev
  simp only [triangle,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨⟨fp,fq,fr⟩,nd,three' l1 l2 l3⟩,free⟩,lev⟩

/-- All six places exchanged with their neighbours. -/
def swap6 (a a' b b' c c' i : Nat) : Nat := swap2 a a' (swap2 b b' (swap2 c c' i))

theorem output_of {d : Diagram} {p q r e f g : Nat} {S : Nat → Nat}
    (ep : KT84.Kernel.edgeAt d.visits.length p = e)
    (eq : KT84.Kernel.edgeAt d.visits.length q = f)
    (er : KT84.Kernel.edgeAt d.visits.length r = g)
    (h : ∀ i, KT84.Kernel.exch d e (KT84.Kernel.exch d f (KT84.Kernel.exch d g i)) = S i) :
    output d p q r =
      ⟨(List.range d.visits.length).map (fun i => KT84.Kernel.get d (S i)),d.hands⟩ := by
  have u : output d p q r = KT84.Kernel.flip3 d (KT84.Kernel.edgeAt d.visits.length p)
      (KT84.Kernel.edgeAt d.visits.length q) (KT84.Kernel.edgeAt d.visits.length r) := rfl
  rw [u,ep,eq,er]
  unfold KT84.Kernel.flip3
  have k : (fun i => KT84.Kernel.get d (KT84.Kernel.exch d e (KT84.Kernel.exch d f
      (KT84.Kernel.exch d g i)))) = (fun i => KT84.Kernel.get d (S i)) := by
    funext i
    rw [h i]
  rw [k]

/-- The rotation at a crossing whose visits stand at p and p'. -/
def Turns (d : Diagram) (p p' : Nat) (x : Bool) : Prop :=
  ∀ u : Bool, KamuiKnot.Sphere.LabelRotation.R (diagram d) (2*p+u.toNat) =
      some (2*p'+(u != x).toNat) ∧
    KamuiKnot.Sphere.LabelRotation.R (diagram d) (2*p'+u.toNat) =
      some (2*p+(u == x).toNat)

/-- Crossing 1 stands at a and b, 2 at a' and c, 3 at b' and c'. The edges
    are a a', b b' and c c'. -/
theorem triangle_at {d : Diagram} {a a' b b' c c' k1 k2 k3 : Nat}
    {x1 x2 x3 s1 s2 s3 l o1 o2 o3 : Bool} (ap : Apart6 a a' b b' c c')
    (n1 : Near2 d.visits.length a a' s1) (n2 : Near2 d.visits.length b b' s2)
    (n3 : Near2 d.visits.length c c' s3)
    (r1 : Turns d a b x1) (r2 : Turns d a' c x2) (r3 : Turns d b' c' x3)
    (e1 : s1 = ((x1 == x2) == l)) (e2 : s2 = ((x1 == x3) == l))
    (e3 : s3 = ((x2 == x3) == l))
    (la : (KT84.Kernel.get d a).natAbs = k1) (lb : (KT84.Kernel.get d b).natAbs = k1)
    (la' : (KT84.Kernel.get d a').natAbs = k2) (lc : (KT84.Kernel.get d c).natAbs = k2)
    (lb' : (KT84.Kernel.get d b').natAbs = k3) (lc' : (KT84.Kernel.get d c').natAbs = k3)
    (k12 : k1 ≠ k2) (k13 : k1 ≠ k3) (k23 : k2 ≠ k3)
    (va : level d a = o1.toNat) (vb : level d b = (!o1).toNat)
    (va' : level d a' = o2.toNat) (vc : level d c = (!o2).toNat)
    (vb' : level d b' = o3.toNat) (vc' : level d c' = (!o3).toNat)
    (top : ¬(o1 = true ∧ o3 = true ∧ o2 = false))
    (low : ¬(o2 = true ∧ o3 = false ∧ o1 = false)) :
    ∃ p q r, triangle d p q r = true ∧ output d p q r =
      ⟨(List.range d.visits.length).map
        (fun i => KT84.Kernel.get d (swap6 a a' b b' c c' i)),d.hands⟩ := by
  obtain ⟨j1,j1',e,ea,ea',side1⟩ := near_facts n1
  obtain ⟨j2,j2',f,eb,eb',side2⟩ := near_facts n2
  obtain ⟨j3,j3',g,ec,ec',side3⟩ := near_facts n3
  have face : ∀ p, p < 2*d.visits.length → KamuiKnot.Sphere.faceNext (diagram d) p =
      KamuiKnot.Sphere.LabelRotation.R (diagram d) (KT84.Reverse.J d p) :=
    fun p h => KT84.InverseFamily.face_rule d p h
  have h1 := height_two side1
  have h2 := height_two side2
  have h3 := height_two side3
  rw [va,va'] at h1
  rw [vb,vb'] at h2
  rw [vc,vc'] at h3
  obtain ⟨lev1,lev2⟩ := levels o1 o2 o3 top low
  rcases turns x1 x2 x3 l with ⟨t1,t2,t3⟩ | ⟨t1,t2,t3⟩
  · rw [← e1,← e3] at t1
    rw [← e2,← e3] at t2
    rw [← e1,← e2] at t3
    refine ⟨2*a+s1.toNat,2*c+s3.toNat,2*b'+(!s2).toNat,?_,?_⟩
    · refine triangle_of ?_ ?_ ?_ ea ec eb' ?_ ?_ ?_ ?_ ?_
      · rw [face _ (bit_cap n1.lt s1),j1,(r2 (!s1)).1,← t1]
      · rw [face _ (bit_cap n3.lt s3),j3,(r3 (!s3)).2,← t2]
      · rw [face _ (bit_cap n2.lt' (!s2)),j2',(r1 s2).2,← t3]
      · rw [half_bit,half_bit,la,lc]
        exact k12
      · rw [half_bit,half_bit,la,lb']
        exact k13
      · rw [half_bit,half_bit,lc,lb']
        exact k23
      · exact apart_pairs (apart_turn ap) side1 side3 side2
      · rw [h1,h2,h3]
        exact lev2
    · refine output_of ea ec eb' ?_
      intro i
      rw [exch_swap side2,exch_swap side3,exch_swap side1,
        swap2_comm (Ne.symm ap.h35) (Ne.symm ap.h45) (Ne.symm ap.h36) (Ne.symm ap.h46)] <;>
        rfl
  · rw [← e1,← e2] at t1
    rw [← e2,← e3] at t2
    rw [← e1,← e3] at t3
    refine ⟨2*a'+(!s1).toNat,2*b+s2.toNat,2*c'+(!s3).toNat,?_,?_⟩
    · refine triangle_of ?_ ?_ ?_ ea' eb ec' ?_ ?_ ?_ ?_ ?_
      · rw [face _ (bit_cap n1.lt' (!s1)),j1',(r1 s1).1,← t1]
      · rw [face _ (bit_cap n2.lt s2),j2,(r3 (!s2)).1,← t2]
      · rw [face _ (bit_cap n3.lt' (!s3)),j3',(r2 s3).2,← t3]
      · rw [half_bit,half_bit,la',lb]
        exact Ne.symm k12
      · rw [half_bit,half_bit,la',lc']
        exact k23
      · rw [half_bit,half_bit,lb,lc']
        exact k13
      · exact apart_pairs ap side1 side2 side3
      · rw [h1,h2,h3]
        exact lev1
    · refine output_of ea' eb ec' ?_
      intro i
      rw [exch_swap side3,exch_swap side2,exch_swap side1] <;> rfl

/-! ## 5. The exchange of places -/

def Sw6 {α : Type} (a a' b b' c c' : α) (s u : α) : Prop :=
  (s = a ∧ u = a') ∨ (s = a' ∧ u = a) ∨ (s = b ∧ u = b') ∨ (s = b' ∧ u = b) ∨
    (s = c ∧ u = c') ∨ (s = c' ∧ u = c)

theorem sw_symm {α : Type} {a a' b b' c c' s u : α} (h : Sw6 a a' b b' c c' s u) :
    Sw6 a a' b b' c c' u s := by
  rcases h with ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩
  · exact Or.inr (Or.inl ⟨y,x⟩)
  · exact Or.inl ⟨y,x⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨y,x⟩)))
  · exact Or.inr (Or.inr (Or.inl ⟨y,x⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨y,x⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨y,x⟩))))

section
variable {a a' b b' c c' : Nat}

theorem swap6_at (h : Apart6 a a' b b' c c') {x y : Nat} (s : Sw6 a a' b b' c c' x y) :
    swap6 a a' b b' c c' x = y := by
  obtain ⟨h12,h13,h14,h15,h16,h23,h24,h25,h26,h34,h35,h36,h45,h46,h56⟩ := h
  unfold swap6
  rcases s with ⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩ <;> rw [i,j]
  · rw [swap2_fix h15 h16,swap2_fix h13 h14,swap2_one]
  · rw [swap2_fix h25 h26,swap2_fix h23 h24,swap2_two]
  · rw [swap2_fix h35 h36,swap2_one,swap2_fix (Ne.symm h14) (Ne.symm h24)]
  · rw [swap2_fix h45 h46,swap2_two,swap2_fix (Ne.symm h13) (Ne.symm h23)]
  · rw [swap2_one,swap2_fix (Ne.symm h36) (Ne.symm h46),
      swap2_fix (Ne.symm h16) (Ne.symm h26)]
  · rw [swap2_two,swap2_fix (Ne.symm h35) (Ne.symm h45),
      swap2_fix (Ne.symm h15) (Ne.symm h25)]

theorem swap6_or (h : Apart6 a a' b b' c c') (i : Nat) :
    swap6 a a' b b' c c' i = i ∨ Sw6 a a' b b' c c' i (swap6 a a' b b' c c' i) := by
  have go : ∀ y, Sw6 a a' b b' c c' i y →
      Sw6 a a' b b' c c' i (swap6 a a' b b' c c' i) := by
    intro y s
    rw [swap6_at h s]
    exact s
  by_cases x1 : i = a
  · exact Or.inr (go a' (Or.inl ⟨x1,rfl⟩))
  by_cases x2 : i = a'
  · exact Or.inr (go a (Or.inr (Or.inl ⟨x2,rfl⟩)))
  by_cases x3 : i = b
  · exact Or.inr (go b' (Or.inr (Or.inr (Or.inl ⟨x3,rfl⟩))))
  by_cases x4 : i = b'
  · exact Or.inr (go b (Or.inr (Or.inr (Or.inr (Or.inl ⟨x4,rfl⟩)))))
  by_cases x5 : i = c
  · exact Or.inr (go c' (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x5,rfl⟩))))))
  by_cases x6 : i = c'
  · exact Or.inr (go c (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨x6,rfl⟩))))))
  left
  unfold swap6
  rw [swap2_fix x5 x6,swap2_fix x3 x4,swap2_fix x1 x2]

theorem swap6_twice (h : Apart6 a a' b b' c c') (i : Nat) :
    swap6 a a' b b' c c' (swap6 a a' b b' c c' i) = i := by
  rcases swap6_or h i with e | s
  · rw [e,e]
  · exact swap6_at h (sw_symm s)

/-- Each pair consists of neighbours. -/
def Beside6 (a a' b b' c c' : Nat) : Prop :=
  (a' = a+1 ∨ a = a'+1) ∧ (b' = b+1 ∨ b = b'+1) ∧ (c' = c+1 ∨ c = c'+1)

theorem sw_near (w : Beside6 a a' b b' c c') {x y : Nat} (s : Sw6 a a' b b' c c' x y) :
    y = x+1 ∨ x = y+1 := by
  obtain ⟨w1,w2,w3⟩ := w
  rcases s with ⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩ <;> omega

theorem swap6_mono (h : Apart6 a a' b b' c c') (w : Beside6 a a' b b' c c') {x y : Nat}
    (lt : y < x) (no : ¬Sw6 a a' b b' c c' y x) :
    swap6 a a' b b' c c' y < swap6 a a' b b' c c' x := by
  have dy := swap6_or h y
  have dx := swap6_or h x
  have ty := swap6_twice h y
  have tx := swap6_twice h x
  have ne : swap6 a a' b b' c c' x ≠ swap6 a a' b b' c c' y := by
    intro e
    rw [e,ty] at tx
    omega
  have off : x ≠ swap6 a a' b b' c c' y ∨ swap6 a a' b b' c c' y = y := by
    rcases dy with e | s
    · exact Or.inr e
    · left
      intro e
      rw [← e] at s
      exact no s
  have ny : swap6 a a' b b' c c' y = y ∨ swap6 a a' b b' c c' y = y+1 ∨
      y = swap6 a a' b b' c c' y+1 := by
    rcases dy with e | s
    · exact Or.inl e
    · exact Or.inr (sw_near w s)
  have nx : swap6 a a' b b' c c' x = x ∨ swap6 a a' b b' c c' x = x+1 ∨
      x = swap6 a a' b b' c c' x+1 := by
    rcases dx with e | s
    · exact Or.inl e
    · exact Or.inr (sw_near w s)
  clear dy dx ty tx
  omega

/-- Two places keep their order unless they are exchanged. -/
theorem swap6_order (h : Apart6 a a' b b' c c') (w : Beside6 a a' b b' c c') {i j : Nat}
    (lt : i < j) :
    (swap6 a a' b b' c c' i < swap6 a a' b b' c c' j ∧
      ¬Sw6 a a' b b' c c' (swap6 a a' b b' c c' i) (swap6 a a' b b' c c' j)) ∨
    (swap6 a a' b b' c c' j < swap6 a a' b b' c c' i ∧
      Sw6 a a' b b' c c' (swap6 a a' b b' c c' j) (swap6 a a' b b' c c' i)) := by
  have ti := swap6_twice h i
  have tj := swap6_twice h j
  by_cases s : Sw6 a a' b b' c c' (swap6 a a' b b' c c' i) (swap6 a a' b b' c c' j)
  · right
    have e1 := swap6_at h s
    have e2 := swap6_at h (sw_symm s)
    rw [ti] at e1
    rw [tj] at e2
    refine ⟨?_,sw_symm s⟩
    omega
  · left
    refine ⟨?_,s⟩
    apply Classical.byContradiction
    intro n
    by_cases e : swap6 a a' b b' c c' j = swap6 a a' b b' c c' i
    · rw [e,ti] at tj
      omega
    · have k := swap6_mono h w (x := swap6 a a' b b' c c' i) (y := swap6 a a' b b' c c' j)
        (by omega) (fun z => s (sw_symm z))
      rw [ti,tj] at k
      omega

theorem swap6_lt (h : Apart6 a a' b b' c c') {N : Nat} (ha : a < N) (ha' : a' < N)
    (hb : b < N) (hb' : b' < N) (hc : c < N) (hc' : c' < N) {i : Nat} (hi : i < N) :
    swap6 a a' b b' c c' i < N := by
  rcases swap6_or h i with e | s
  · rw [e]
    exact hi
  · rcases s with ⟨_,j⟩ | ⟨_,j⟩ | ⟨_,j⟩ | ⟨_,j⟩ | ⟨_,j⟩ | ⟨_,j⟩ <;> rw [j] <;>
      assumption

theorem sw_only (h : Apart6 a a' b b' c c') {x y k : Nat} (s : Sw6 a a' b b' c c' x y)
    (z : Sw6 a a' b b' c c' x k) : k = y :=
  (swap6_at h z).symm.trans (swap6_at h s)

end

/-! ## 6. Places in a sorted list -/

theorem at_lt {α : Type} {r : α → α → Prop} : ∀ (l : List α), l.Pairwise r →
    ∀ (m m' : Nat) (s u : α), m < m' → l[m]? = some s → l[m']? = some u → r s u := by
  intro l
  induction l with
  | nil =>
    intro _ m m' s u _ hs _
    simp at hs
  | cons x l ih =>
    intro p m m' s u lt hs hu
    have p' := List.pairwise_cons.mp p
    cases m' with
    | zero => omega
    | succ k =>
      have hu' : l[k]? = some u := hu
      cases m with
      | zero =>
        have e : x = s := Option.some.inj hs
        rw [← e]
        exact p'.1 u (List.mem_of_getElem? hu')
      | succ j => exact ih p'.2 j k s u (by omega) hs hu'

theorem range_lt (n : Nat) : (List.range n).Pairwise (fun a b => a < b) := by
  induction n with
  | zero => exact List.Pairwise.nil
  | succ n ih =>
    rw [List.range_succ]
    refine List.pairwise_append.mpr ⟨ih,?_,?_⟩
    · exact List.pairwise_cons.mpr ⟨fun b hb => (by cases hb),List.Pairwise.nil⟩
    · intro a ha b hb
      have x := List.mem_range.mp ha
      have y : b = n := List.mem_singleton.mp hb
      show a < b
      omega

theorem place_lt {α : Type} {l : List α} {m : Nat} {s : α} (h : l[m]? = some s) :
    m < l.length := by
  apply Classical.byContradiction
  intro n
  rw [List.getElem?_eq_none_iff.mpr (by omega)] at h
  cases h

theorem letter_at {P : Knot} {d : Diagram} {t : List (Nat × Nat)} {n : Nat → Nat → Nat}
    (gp : Generic P) (l : Log P d t n) {j : Nat} {s : Nat × Nat} (hs : t[j]? = some s) :
    (⟨(KT84.Kernel.get d j).natAbs,decide (KT84.Kernel.get d j > 0),
      decide ((d.hands[(KT84.Kernel.get d j).natAbs-1]?.getD 0) > 0)⟩ : Visit) =
      letter P n s := by
  have k : (decode d)[j]? = some (letter P n s) := by
    rw [word gp l,List.getElem?_map,hs] <;> rfl
  unfold decode at k
  rw [List.getElem?_map] at k
  cases hv : d.visits[j]? with
  | none =>
    rw [hv] at k
    simp at k
  | some v =>
    rw [hv] at k
    have g : KT84.Kernel.get d j = v := by
      show d.visits[j]?.getD 0 = v
      rw [hv] <;> rfl
    rw [g]
    exact Option.some.inj k

open Classical in
theorem marks_at {P : Knot} {d : Diagram} {t : List (Nat × Nat)} {n : Nat → Nat → Nat}
    (gp : Generic P) (l : Log P d t n) {j : Nat} {s : Nat × Nat} (hs : t[j]? = some s)
    {o : Bool} (ho : o = true ↔ Over P s.1 s.2) :
    (KT84.Kernel.get d j).natAbs = n s.1 s.2 ∧ level d j = o.toNat := by
  have k := letter_at gp l hs
  refine ⟨congrArg Visit.name k,?_⟩
  have v : decide (KT84.Kernel.get d j > 0) = decide (Over P s.1 s.2) :=
    congrArg Visit.over k
  unfold level
  by_cases x : KT84.Kernel.get d j > 0
  · rw [decide_eq_true x] at v
    have e : o = true := ho.mpr (of_decide_eq_true v.symm)
    rw [ite_eq_left x,e] <;> rfl
  · rw [decide_eq_false x] at v
    have e : o = false := by
      cases o with
      | false => rfl
      | true => exact absurd (ho.mp rfl) (of_decide_eq_false v.symm)
    rw [ite_eq_right x,e] <;> rfl

/-- The words of two corresponding lists of visits. -/
theorem twin_word {P Q : Knot} {d e : Diagram} {t t' u : List (Nat × Nat)}
    {n n' g : Nat → Nat → Nat} (gp : Generic P) (gq : Generic Q) (w : Twin P Q g)
    (l : Log P d t n) (l' : Log Q e t' n') (all : ∀ s, s ∈ u → Crosses P s.1 s.2) :
    Orbit (u.map (letter P n)) ((u.map (visit g)).map (letter Q n')) := by
  rw [List.map_map]
  have eq : u.map (letter Q n' ∘ visit g) = u.map (fun s =>
      (⟨n' (g s.1 s.2) (g s.2 s.1),(letter P n s).over,(letter P n s).hand⟩ : Visit)) := by
    apply List.map_congr_left
    intro s hs
    have cr := all s hs
    obtain ⟨j,k⟩ := s
    have cr : Crosses P j k := cr
    show letter Q n' (g j k,g k j) =
      ⟨n' (g j k) (g k j),(letter P n (j,k)).over,(letter P n (j,k)).hand⟩
    by_cases o : Over P j k
    · rw [letter_over (w.over j k o),letter_over o]
      exact congrArg (fun b => (⟨n' (g j k) (g k j),true,b⟩ : Visit))
        (decide_eq_decide.mpr (w.hand j k cr))
    · have no : ¬Over Q (g j k) (g k j) :=
        (over_flip gq (w.up j k cr)).mp (w.over k j ((over_flip gp cr).mpr o))
      rw [letter_under no,letter_under o]
      exact congrArg (fun b => (⟨n' (g j k) (g k j),false,b⟩ : Visit))
        (decide_eq_decide.mpr (w.hand k j (crosses_symm cr)))
  rw [eq]
  refine pattern u (fun s => n s.1 s.2) (fun s => n' (g s.1 s.2) (g s.2 s.1))
    (fun s => (letter P n s).over) (fun s => (letter P n s).hand) ?_
  intro s hs v hv
  have cs := all s hs
  have cu := all v hv
  have left := name_iff l cs cu
  have right := name_iff l' (s := (g s.1 s.2,g s.2 s.1)) (u := (g v.1 v.2,g v.2 v.1))
    (w.up _ _ cs) (w.up _ _ cu)
  constructor
  · intro h
    apply right.mpr
    rcases left.mp h with ⟨x,y⟩ | ⟨x,y⟩
    · refine Or.inl ⟨?_,?_⟩
      · show g s.1 s.2 = g v.1 v.2
        rw [x,y]
      · show g s.2 s.1 = g v.2 v.1
        rw [x,y]
    · refine Or.inr ⟨?_,?_⟩
      · show g s.1 s.2 = g v.2 v.1
        rw [x,y]
      · show g s.2 s.1 = g v.1 v.2
        rw [x,y]
  · intro h
    apply left.mpr
    rcases right.mp h with ⟨x,y⟩ | ⟨x,y⟩
    · have x' : g s.1 s.2 = g v.1 v.2 := x
      have y' : g s.2 s.1 = g v.2 v.1 := y
      exact Or.inl (w.inj _ _ _ _ cs cu x' y')
    · have x' : g s.1 s.2 = g v.2 v.1 := x
      have y' : g s.2 s.1 = g v.1 v.2 := y
      exact Or.inr (w.inj _ _ _ _ cs (crosses_symm cu) x' y')

/-! ## 7. The exchange of three pairs of visits -/

/-- The same crossing from the other strand. -/
def other (s : Nat × Nat) : Nat × Nat := (s.2,s.1)

/-- A, B and C are visits of three crossings. The pairs A B, A' C and B' C'
    change their order, A' being the other visit of A, and no other pair. -/
structure Trade (P Q : Knot) (g : Nat → Nat → Nat) (A B C : Nat × Nat) : Prop where
  twin : Twin P Q g
  ca : Crosses P A.1 A.2
  cb : Crosses P B.1 B.2
  cc : Crosses P C.1 C.2
  free : Apart6 A B (other A) C (other B) (other C)
  keep : ∀ s u : Nat × Nat, Crosses P s.1 s.2 → Crosses P u.1 u.2 → Before P s u →
    ¬Sw6 A B (other A) C (other B) (other C) s u → Before Q (visit g s) (visit g u)
  flip : ∀ s u : Nat × Nat, Crosses P s.1 s.2 → Crosses P u.1 u.2 → Before P s u →
    Sw6 A B (other A) C (other B) (other C) s u → Before Q (visit g u) (visit g s)
  face : ∃ l : Prop,
    (Before P A B ↔ ((0 < d2 P A.1 A.2 ↔ 0 < d2 P B.1 B.2) ↔ l)) ∧
    (Before P (other A) C ↔ ((0 < d2 P A.1 A.2 ↔ 0 < d2 P C.1 C.2) ↔ l)) ∧
    (Before P (other B) (other C) ↔ ((0 < d2 P B.1 B.2 ↔ 0 < d2 P C.1 C.2) ↔ l))
  top : ¬(Over P A.1 A.2 ∧ Over P C.1 C.2 ∧ ¬Over P B.1 B.2)
  low : ¬(Over P B.1 B.2 ∧ ¬Over P C.1 C.2 ∧ ¬Over P A.1 A.2)

theorem bool_of (p : Prop) : ∃ b : Bool, b = true ↔ p := by
  by_cases h : p
  · exact ⟨true,⟨fun _ => h,fun _ => rfl⟩⟩
  · exact ⟨false,⟨fun z => (by cases z),fun z => absurd z h⟩⟩

theorem bool_rule : ∀ s x y l : Bool,
    (s = true ↔ ((x = true ↔ y = true) ↔ l = true)) → s = ((x == y) == l) := by
  decide

theorem bool_not {b : Bool} {p q : Prop} (h : b = true ↔ p) (k : q ↔ ¬p) :
    (!b) = true ↔ q := by
  rw [k,← h]
  cases b <;> decide

theorem bool_false {b : Bool} {p : Prop} (h : b = true ↔ p) : b = false ↔ ¬p := by
  rw [← h]
  cases b <;> decide

theorem trade_same {P Q : Knot} {d e : Diagram} {g : Nat → Nat → Nat} {A B C : Nat × Nat}
    (gp : Generic P) (gq : Generic Q) (T : Trade P Q g A B C) (rd : Reads P d)
    (vd : Valid d) (re : Reads Q e) :
    ∃ x p q r, Valid x ∧ Same d x ∧ triangle x p q r = true ∧ Same (output x p q r) e := by
  obtain ⟨t,n,l⟩ := log_of rd
  obtain ⟨t',n',l'⟩ := log_of re
  have ca := T.ca
  have cb := T.cb
  have cc := T.cc
  have ca' : Crosses P (other A).1 (other A).2 := crosses_symm ca
  have cb' : Crosses P (other B).1 (other B).2 := crosses_symm cb
  have cc' : Crosses P (other C).1 (other C).2 := crosses_symm cc
  -- places
  have some' : ∀ s : Nat × Nat, Crosses P s.1 s.2 → ∃ m, t[m]? = some s := fun s h =>
    List.mem_iff_getElem?.mp ((l.mem s).mpr h)
  obtain ⟨a,ha⟩ := some' A ca
  obtain ⟨a',ha'⟩ := some' B cb
  obtain ⟨b,hb⟩ := some' (other A) ca'
  obtain ⟨b',hb'⟩ := some' C cc
  obtain ⟨c,hc⟩ := some' (other B) cb'
  obtain ⟨c',hc'⟩ := some' (other C) cc'
  have cross_at : ∀ {m : Nat} {s : Nat × Nat}, t[m]? = some s → Crosses P s.1 s.2 :=
    fun h => (l.mem _).mp (List.mem_of_getElem? h)
  have uniq : ∀ {m m' : Nat} {s : Nat × Nat}, t[m]? = some s → t[m']? = some s →
      m = m' := by
    intro m m' s h h'
    have apart' : ∀ i j : Nat, i < j → t[i]? = some s → t[j]? = some s → False :=
      fun i j k h h' =>
        (at_lt (r := fun x y : Nat × Nat => x ≠ y) t l.nodup i j s s k h h') rfl
    rcases Nat.lt_trichotomy m m' with k | k | k
    · exact (apart' m m' k h h').elim
    · exact k
    · exact (apart' m' m k h' h).elim
  have sep : ∀ {m m' : Nat} {s u : Nat × Nat}, t[m]? = some s → t[m']? = some u →
      s ≠ u → m ≠ m' := by
    intro m m' s u h h' ne z
    rw [z] at h
    exact ne (Option.some.inj (h.symm.trans h'))
  have F := T.free
  have ap : Apart6 a a' b b' c c' := ⟨sep ha ha' F.h12,sep ha hb F.h13,sep ha hb' F.h14,
    sep ha hc F.h15,sep ha hc' F.h16,sep ha' hb F.h23,sep ha' hb' F.h24,sep ha' hc F.h25,
    sep ha' hc' F.h26,sep hb hb' F.h34,sep hb hc F.h35,sep hb hc' F.h36,sep hb' hc F.h45,
    sep hb' hc' F.h46,sep hc hc' F.h56⟩
  -- exchanged places and exchanged visits
  have down : ∀ {m m' : Nat} {s u : Nat × Nat}, t[m]? = some s → t[m']? = some u →
      Sw6 A B (other A) C (other B) (other C) s u → Sw6 a a' b b' c c' m m' := by
    intro m m' s u h h' w
    rcases w with ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩ <;>
      rw [x] at h <;> rw [y] at h'
    · exact Or.inl ⟨uniq h ha,uniq h' ha'⟩
    · exact Or.inr (Or.inl ⟨uniq h ha',uniq h' ha⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨uniq h hb,uniq h' hb'⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨uniq h hb',uniq h' hb⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨uniq h hc,uniq h' hc'⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨uniq h hc',uniq h' hc⟩))))
  have up : ∀ {m m' : Nat} {s u : Nat × Nat}, t[m]? = some s → t[m']? = some u →
      Sw6 a a' b b' c c' m m' → Sw6 A B (other A) C (other B) (other C) s u := by
    intro m m' s u h h' w
    have same : ∀ {k : Nat} {v w : Nat × Nat}, t[k]? = some v → t[k]? = some w → v = w :=
      fun p q => Option.some.inj (p.symm.trans q)
    rcases w with ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩ <;>
      rw [x] at h <;> rw [y] at h'
    · exact Or.inl ⟨same h ha,same h' ha'⟩
    · exact Or.inr (Or.inl ⟨same h ha',same h' ha⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨same h hb,same h' hb'⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨same h hb',same h' hb⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨same h hc,same h' hc'⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨same h hc',same h' hc⟩))))
  have before : ∀ {m m' : Nat} {s u : Nat × Nat}, m < m' → t[m]? = some s →
      t[m']? = some u → Before P s u := fun k h h' =>
    at_lt (r := Before P) t l.sort _ _ _ _ k h h'
  have step : ∀ {m m' : Nat} {s u : Nat × Nat}, m < m' → t[m]? = some s →
      t[m']? = some u → ¬Sw6 a a' b b' c c' m m' → Before Q (visit g s) (visit g u) :=
    fun k h h' no => T.keep _ _ (cross_at h) (cross_at h') (before k h h')
      (fun z => no (down h h' z))
  have back : ∀ {m m' : Nat} {s u : Nat × Nat}, m < m' → t[m]? = some s →
      t[m']? = some u → Sw6 a a' b b' c c' m m' → Before Q (visit g u) (visit g s) :=
    fun k h h' yes => T.flip _ _ (cross_at h) (cross_at h') (before k h h') (up h h' yes)
  have cross_to : ∀ {m : Nat} {s : Nat × Nat}, t[m]? = some s →
      Crosses Q (visit g s).1 (visit g s).2 := fun h => T.twin.up _ _ (cross_at h)
  -- exchanged places are neighbours
  have next : ∀ {m m' : Nat} {s u : Nat × Nat}, m < m' → t[m]? = some s →
      t[m']? = some u → Sw6 a a' b b' c c' m m' → m' = m+1 := by
    intro m m' s u lt h h' sw
    apply Classical.byContradiction
    intro ne
    have lim := place_lt h'
    obtain ⟨z,hz⟩ : ∃ z, t[m+1]? = some z := ⟨_,List.getElem?_eq_getElem (by omega)⟩
    have p1 : Before Q (visit g s) (visit g z) := by
      refine step (by omega) h hz ?_
      intro k
      have := sw_only ap sw k
      omega
    have p2 : Before Q (visit g z) (visit g u) := by
      refine step (by omega) hz h' ?_
      intro k
      have := sw_only ap (sw_symm sw) (sw_symm k)
      omega
    exact before_asym (cross_to h) (cross_to h')
      (before_trans (cross_to h) (cross_to hz) (cross_to h') p1 p2) (back lt h h' sw)
  have len := l.len
  have pair : ∀ {m m' : Nat} {s u : Nat × Nat} {x : Bool}, t[m]? = some s →
      t[m']? = some u → Sw6 a a' b b' c c' m m' → m ≠ m' → (x = true ↔ Before P s u) →
      Near2 d.visits.length m m' x := by
    intro m m' s u x h h' sw ne hx
    have l1 := place_lt h
    have l2 := place_lt h'
    refine ⟨by omega,by omega,?_,?_⟩
    · intro z
      have k := hx.mp z
      rcases Nat.lt_trichotomy m m' with j | j | j
      · exact next j h h' sw
      · exact absurd j ne
      · exact absurd (before j h' h) (before_asym (cross_at h) (cross_at h') k)
    · intro z
      have k := (bool_false hx).mp z
      rcases Nat.lt_trichotomy m m' with j | j | j
      · exact absurd (before j h h') k
      · exact absurd j ne
      · exact next j h' h (sw_symm sw)
  have w1 : Sw6 a a' b b' c c' a a' := Or.inl ⟨rfl,rfl⟩
  have w2 : Sw6 a a' b b' c c' b b' := Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))
  have w3 : Sw6 a a' b b' c c' c c' :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))
  -- signs
  obtain ⟨L,f1,f2,f3⟩ := T.face
  obtain ⟨x1,hx1⟩ := bool_of (0 < d2 P A.1 A.2)
  obtain ⟨x2,hx2⟩ := bool_of (0 < d2 P B.1 B.2)
  obtain ⟨x3,hx3⟩ := bool_of (0 < d2 P C.1 C.2)
  obtain ⟨y,hy⟩ := bool_of L
  obtain ⟨s1,hs1⟩ := bool_of (Before P A B)
  obtain ⟨s2,hs2⟩ := bool_of (Before P (other A) C)
  obtain ⟨s3,hs3⟩ := bool_of (Before P (other B) (other C))
  obtain ⟨o1,ho1⟩ := bool_of (Over P A.1 A.2)
  obtain ⟨o2,ho2⟩ := bool_of (Over P B.1 B.2)
  obtain ⟨o3,ho3⟩ := bool_of (Over P C.1 C.2)
  have e1 : s1 = ((x1 == x2) == y) := by
    apply bool_rule
    rw [hs1,hx1,hx2,hy]
    exact f1
  have e2 : s2 = ((x1 == x3) == y) := by
    apply bool_rule
    rw [hs2,hx1,hx3,hy]
    exact f2
  have e3 : s3 = ((x2 == x3) == y) := by
    apply bool_rule
    rw [hs3,hx2,hx3,hy]
    exact f3
  have n1 := pair ha ha' w1 ap.h12 hs1
  have n2 := pair hb hb' w2 ap.h34 hs2
  have n3 := pair hc hc' w3 ap.h56 hs3
  have occ := KT84.LocalInventory.of_valid vd
  have r1 : Turns d a b x1 := fun u => spin gp l occ ca ha hb ap.h13 x1 hx1 u
  have r2 : Turns d a' c x2 := fun u => spin gp l occ cb ha' hc ap.h25 x2 hx2 u
  have r3 : Turns d b' c' x3 := fun u => spin gp l occ cc hb' hc' ap.h46 x3 hx3 u
  -- names and heights
  obtain ⟨la,va⟩ := marks_at gp l ha ho1
  obtain ⟨la',va'⟩ := marks_at gp l ha' ho2
  obtain ⟨lb',vb'⟩ := marks_at gp l hb' ho3
  have no1 : (!o1) = true ↔ Over P (other A).1 (other A).2 := bool_not ho1 (over_flip gp ca)
  have no2 : (!o2) = true ↔ Over P (other B).1 (other B).2 := bool_not ho2 (over_flip gp cb)
  have no3 : (!o3) = true ↔ Over P (other C).1 (other C).2 := bool_not ho3 (over_flip gp cc)
  obtain ⟨lb,vb⟩ := marks_at gp l hb no1
  obtain ⟨lc,vc⟩ := marks_at gp l hc no2
  obtain ⟨lc',vc'⟩ := marks_at gp l hc' no3
  have lb : (KT84.Kernel.get d b).natAbs = n A.1 A.2 := lb.trans (l.sym A.2 A.1)
  have lc : (KT84.Kernel.get d c).natAbs = n B.1 B.2 := lc.trans (l.sym B.2 B.1)
  have lc' : (KT84.Kernel.get d c').natAbs = n C.1 C.2 := lc'.trans (l.sym C.2 C.1)
  have far : ∀ s u : Nat × Nat, Crosses P s.1 s.2 → Crosses P u.1 u.2 → s ≠ u →
      s ≠ other u → n s.1 s.2 ≠ n u.1 u.2 := by
    intro s u cs cu ne ne' z
    rcases (name_iff l cs cu).mp z with ⟨i,j⟩ | ⟨i,j⟩
    · exact ne (Prod.ext i j)
    · exact ne' (Prod.ext i j)
  have top : ¬(o1 = true ∧ o3 = true ∧ o2 = false) := by
    rintro ⟨i,j,k⟩
    exact T.top ⟨ho1.mp i,ho3.mp j,(bool_false ho2).mp k⟩
  have low : ¬(o2 = true ∧ o3 = false ∧ o1 = false) := by
    rintro ⟨i,j,k⟩
    exact T.low ⟨ho2.mp i,(bool_false ho3).mp j,(bool_false ho1).mp k⟩
  obtain ⟨p,q,r,tri,out⟩ := triangle_at ap n1 n2 n3 r1 r2 r3 e1 e2 e3 la lb la' lc lb' lc'
    (far A B ca cb F.h12 F.h15) (far A C ca cc F.h14 F.h16) (far B C cb cc F.h24 F.h26)
    va vb va' vc vb' vc' top low
  refine ⟨d,p,q,r,vd,KT84.Kernel.same_refl d,tri,?_⟩
  rw [out]
  -- the new order of the visits
  have near6 : Beside6 a a' b b' c c' := by
    have side : ∀ {m m' : Nat} {x : Bool}, Near2 d.visits.length m m' x →
        m' = m+1 ∨ m = m'+1 := by
      intro m m' x k
      cases x with
      | true => exact Or.inl (k.up rfl)
      | false => exact Or.inr (k.down rfl)
    exact ⟨side n1,side n2,side n3⟩
  have inside : ∀ {i : Nat}, i < d.visits.length →
      swap6 a a' b b' c c' i < d.visits.length := fun h =>
    swap6_lt ap n1.lt n1.lt' n2.lt n2.lt' n3.lt n3.lt' h
  obtain ⟨seat,hat⟩ : ∃ f : Nat → Nat × Nat, ∀ j, j < d.visits.length →
      t[j]? = some (f j) := by
    refine ⟨fun j => t[j]?.getD (0,0),?_⟩
    intro j hj
    obtain ⟨s,hs⟩ : ∃ s, t[j]? = some s := ⟨_,List.getElem?_eq_getElem (by omega)⟩
    show t[j]? = some (t[j]?.getD (0,0))
    rw [hs] <;> rfl
  have sorted : ∀ {i j : Nat}, i < j → j < d.visits.length →
      Before Q (visit g (seat (swap6 a a' b b' c c' i)))
        (visit g (seat (swap6 a a' b b' c c' j))) := by
    intro i j lt hj
    have hi' := hat _ (inside (show i < d.visits.length by omega))
    have hj' := hat _ (inside hj)
    rcases swap6_order ap near6 lt with ⟨k,no⟩ | ⟨k,yes⟩
    · exact step k hi' hj' no
    · exact back k hj' hi' yes
  have cross_new : ∀ {i : Nat}, i < d.visits.length →
      Crosses Q (visit g (seat (swap6 a a' b b' c c' i))).1
        (visit g (seat (swap6 a a' b b' c c' i))).2 := fun h => cross_to (hat _ (inside h))
  have list : (List.range d.visits.length).map
      (fun i => visit g (seat (swap6 a a' b b' c c' i))) = t' := by
    refine sorted_unique (r := Before Q) ?_ l'.nodup ?_ l'.sort ?_ ?_
    · refine map_nodup List.nodup_range ?_
      intro i hi j hj e
      have hi := List.mem_range.mp hi
      have hj := List.mem_range.mp hj
      have e : visit g (seat (swap6 a a' b b' c c' i)) =
        visit g (seat (swap6 a a' b b' c c' j)) := e
      rcases Nat.lt_trichotomy i j with k | k | k
      · exfalso
        have z := sorted k hj
        rw [← e] at z
        exact before_asym (cross_new hi) (cross_new hi) z z
      · exact k
      · exfalso
        have z := sorted k hi
        rw [← e] at z
        exact before_asym (cross_new hi) (cross_new hi) z z
    · refine map_sorted (range_lt _) ?_
      intro i _ j hj k
      exact sorted k (List.mem_range.mp hj)
    · intro x
      constructor
      · intro hx
        obtain ⟨i,hi,e'⟩ := List.mem_map.mp hx
        rw [← e']
        exact (l'.mem _).mpr (cross_new (List.mem_range.mp hi))
      · intro hx
        obtain ⟨s,cs,es⟩ := visit_onto T.twin ((l'.mem x).mp hx)
        obtain ⟨m,hm⟩ := some' s cs
        have lm : m < d.visits.length := by
          have := place_lt hm
          omega
        refine List.mem_map.mpr ⟨swap6 a a' b b' c c' m,List.mem_range.mpr (inside lm),?_⟩
        show visit g (seat (swap6 a a' b b' c c' (swap6 a a' b b' c c' m))) = x
        rw [swap6_twice ap m,← es]
        exact congrArg (visit g) (Option.some.inj ((hat m lm).symm.trans hm))
    · intro x hx y' hy'
      obtain ⟨i,hi,ei⟩ := List.mem_map.mp hx
      obtain ⟨j,hj,ej⟩ := List.mem_map.mp hy'
      rw [← ei,← ej]
      exact before_asym (cross_new (List.mem_range.mp hi)) (cross_new (List.mem_range.mp hj))
  have spell' : decode ⟨(List.range d.visits.length).map
      (fun i => KT84.Kernel.get d (swap6 a a' b b' c c' i)),d.hands⟩ =
      ((List.range d.visits.length).map (fun i => seat (swap6 a a' b b' c c' i))).map
        (letter P n) := by
    show ((List.range d.visits.length).map
      (fun i => KT84.Kernel.get d (swap6 a a' b b' c c' i))).map (fun v =>
        (⟨v.natAbs,decide (v > 0),decide ((d.hands[v.natAbs-1]?.getD 0) > 0)⟩ : Visit)) = _
    rw [List.map_map,List.map_map]
    apply List.map_congr_left
    intro i hi
    exact letter_at gp l (hat _ (inside (List.mem_range.mp hi)))
  refine ⟨?_,?_⟩
  · rw [spell',word gq l',← list]
    have w := twin_word (u := (List.range d.visits.length).map
      (fun i => seat (swap6 a a' b b' c c' i))) gp gq T.twin l l' (by
        intro s hs
        obtain ⟨i,hi,ei⟩ := List.mem_map.mp hs
        rw [← ei]
        exact cross_at (hat _ (inside (List.mem_range.mp hi))))
    have m : ((List.range d.visits.length).map
        (fun i => seat (swap6 a a' b b' c c' i))).map (visit g) =
        (List.range d.visits.length).map
          (fun i => visit g (seat (swap6 a a' b b' c c' i))) := by
      rw [List.map_map] <;> rfl
    rw [m] at w
    exact w
  · have k := congrArg List.length list
    rw [List.length_map,List.length_range] at k
    have i1 := l.two
    have i2 := l'.two
    show crossings d = crossings e
    omega

/-! ## 8. The same exchange read backwards -/

theorem twin_over {P Q : Knot} {g : Nat → Nat → Nat} (gp : Generic P) (gq : Generic Q)
    (w : Twin P Q g) {a b : Nat} (cr : Crosses P a b) :
    Over Q (g a b) (g b a) ↔ Over P a b := by
  constructor
  · intro o
    apply Classical.byContradiction
    intro n
    exact (over_flip gq (w.up a b cr)).mp (w.over b a ((over_flip gp cr).mpr n)) o
  · exact w.over a b

theorem back_twin {P Q : Knot} {g h : Nat → Nat → Nat} (gp : Generic P) (gq : Generic Q)
    (w : Twin P Q g) (hh : ∀ a b, Crosses P a b → h (g a b) (g b a) = a) : Twin Q P h := by
  have origin : ∀ x y, Crosses Q x y → ∃ a b, Crosses P a b ∧ g a b = x ∧ g b a = y ∧
      h x y = a ∧ h y x = b := by
    intro x y c
    obtain ⟨a,b,ca,ex,ey⟩ := w.onto x y c
    refine ⟨a,b,ca,ex,ey,?_,?_⟩
    · rw [← ex,← ey]
      exact hh a b ca
    · rw [← ex,← ey]
      exact hh b a (crosses_symm ca)
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x y c
    obtain ⟨a,b,ca,_,_,e1,e2⟩ := origin x y c
    rw [e1,e2]
    exact ca
  · intro x y o
    obtain ⟨a,b,ca,ex,ey,e1,e2⟩ := origin x y o.1
    rw [e1,e2]
    rw [← ex,← ey] at o
    exact (twin_over gp gq w ca).mp o
  · intro x y c
    obtain ⟨a,b,ca,ex,ey,e1,e2⟩ := origin x y c
    rw [e1,e2,← ex,← ey]
    exact (w.hand a b ca).symm
  · intro x y x' y' c c' i j
    obtain ⟨a,b,_,ex,ey,e1,e2⟩ := origin x y c
    obtain ⟨a2,b2,_,ex',ey',e1',e2'⟩ := origin x' y' c'
    rw [e1,e1'] at i
    rw [e2,e2'] at j
    refine ⟨?_,?_⟩
    · rw [← ex,← ex',i,j]
    · rw [← ey,← ey',i,j]
  · intro a b ca
    exact ⟨g a b,g b a,w.up a b ca,hh a b ca,hh b a (crosses_symm ca)⟩

theorem sign_back {b b' x x' y y' l : Prop} (h : b' ↔ ¬b) (hx : x' ↔ x) (hy : y' ↔ y)
    (e : b ↔ ((x ↔ y) ↔ l)) : b' ↔ ((x' ↔ y') ↔ ¬l) := by
  rw [h,hx,hy,e]
  by_cases p : x <;> by_cases q : y <;> by_cases r : l <;> simp [p,q,r]

theorem trade_back {P Q : Knot} {g h : Nat → Nat → Nat} {A B C : Nat × Nat}
    (gp : Generic P) (gq : Generic Q) (T : Trade P Q g A B C)
    (hh : ∀ a b, Crosses P a b → h (g a b) (g b a) = a) :
    Trade Q P h (visit g A) (visit g B) (visit g C) := by
  have w := T.twin
  have ca := T.ca
  have cb := T.cb
  have cc := T.cc
  have ca' : Crosses P (other A).1 (other A).2 := crosses_symm ca
  have cb' : Crosses P (other B).1 (other B).2 := crosses_symm cb
  have cc' : Crosses P (other C).1 (other C).2 := crosses_symm cc
  have inj : ∀ {s u : Nat × Nat}, Crosses P s.1 s.2 → Crosses P u.1 u.2 → s ≠ u →
      visit g s ≠ visit g u := fun cs cu ne z => ne (visit_inj w cs cu z)
  have key : ∀ s : Nat × Nat, Crosses P s.1 s.2 → visit h (visit g s) = s := by
    intro s cs
    exact Prod.ext (hh s.1 s.2 cs) (hh s.2 s.1 (crosses_symm cs))
  have lift : ∀ {s u : Nat × Nat}, Sw6 A B (other A) C (other B) (other C) s u →
      Sw6 (visit g A) (visit g B) (other (visit g A)) (visit g C) (other (visit g B))
        (other (visit g C)) (visit g s) (visit g u) := by
    intro s u k
    rcases k with ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩ <;> rw [x,y]
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))))
  have lower : ∀ {s u : Nat × Nat}, Crosses P s.1 s.2 → Crosses P u.1 u.2 →
      Sw6 (visit g A) (visit g B) (other (visit g A)) (visit g C) (other (visit g B))
        (other (visit g C)) (visit g s) (visit g u) →
      Sw6 A B (other A) C (other B) (other C) s u := by
    intro s u cs cu k
    rcases k with ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩
    · exact Or.inl ⟨visit_inj w cs ca x,visit_inj w cu cb y⟩
    · exact Or.inr (Or.inl ⟨visit_inj w cs cb x,visit_inj w cu ca y⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨visit_inj w cs ca' x,visit_inj w cu cc y⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨visit_inj w cs cc x,visit_inj w cu ca' y⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨visit_inj w cs cb' x,visit_inj w cu cc' y⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr ⟨visit_inj w cs cc' x,visit_inj w cu cb' y⟩))))
  have up : ∀ {s : Nat × Nat}, Crosses P s.1 s.2 → Crosses Q (visit g s).1 (visit g s).2 :=
    fun cs => w.up _ _ cs
  have turn : ∀ {s u : Nat × Nat}, Crosses P s.1 s.2 → Crosses P u.1 u.2 → s ≠ u →
      Sw6 A B (other A) C (other B) (other C) s u →
      (Before Q (visit g s) (visit g u) ↔ ¬Before P s u) := by
    intro s u cs cu ne k
    constructor
    · intro x y
      exact before_asym (up cs) (up cu) x (T.flip s u cs cu y k)
    · intro x
      rcases before_total gp cs cu ne with y | y
      · exact absurd y x
      · exact T.flip u s cu cs y (sw_symm k)
  have F := T.free
  refine ⟨back_twin gp gq w hh,up ca,up cb,up cc,?_,?_,?_,?_,?_,?_⟩
  · exact ⟨inj ca cb F.h12,inj ca ca' F.h13,inj ca cc F.h14,inj ca cb' F.h15,
      inj ca cc' F.h16,inj cb ca' F.h23,inj cb cc F.h24,inj cb cb' F.h25,inj cb cc' F.h26,
      inj ca' cc F.h34,inj ca' cb' F.h35,inj ca' cc' F.h36,inj cc cb' F.h45,
      inj cc cc' F.h46,inj cb' cc' F.h56⟩
  · intro x y cx cy be no
    obtain ⟨s,cs,es⟩ := visit_onto w cx
    obtain ⟨u,cu,eu⟩ := visit_onto w cy
    rw [← es,← eu] at be no
    rw [← es,← eu,key s cs,key u cu]
    have ne : s ≠ u := by
      intro z
      rw [z] at be
      exact before_asym (up cu) (up cu) be be
    rcases before_total gp cs cu ne with k | k
    · exact k
    · exfalso
      exact before_asym (up cs) (up cu) be
        (T.keep u s cu cs k (fun z => no (lift (sw_symm z))))
  · intro x y cx cy be yes
    obtain ⟨s,cs,es⟩ := visit_onto w cx
    obtain ⟨u,cu,eu⟩ := visit_onto w cy
    rw [← es,← eu] at be yes
    rw [← es,← eu,key s cs,key u cu]
    have ne : s ≠ u := by
      intro z
      rw [z] at be
      exact before_asym (up cu) (up cu) be be
    rcases before_total gp cs cu ne with k | k
    · exact absurd k ((turn cs cu ne (lower cs cu yes)).mp be)
    · exact k
  · obtain ⟨L,f1,f2,f3⟩ := T.face
    have hA : 0 < d2 Q (visit g A).1 (visit g A).2 ↔ 0 < d2 P A.1 A.2 := w.hand _ _ ca
    have hB : 0 < d2 Q (visit g B).1 (visit g B).2 ↔ 0 < d2 P B.1 B.2 := w.hand _ _ cb
    have hC : 0 < d2 Q (visit g C).1 (visit g C).2 ↔ 0 < d2 P C.1 C.2 := w.hand _ _ cc
    refine ⟨¬L,?_,?_,?_⟩
    · exact sign_back (turn ca cb F.h12 (Or.inl ⟨rfl,rfl⟩)) hA hB f1
    · exact sign_back (turn ca' cc F.h34 (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))) hA hC f2
    · exact sign_back (turn cb' cc' F.h56
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))))) hB hC f3
  · have i := twin_over gp gq w ca
    have j := twin_over gp gq w cb
    have k := twin_over gp gq w cc
    rintro ⟨x,y,z⟩
    exact T.top ⟨i.mp x,k.mp y,fun v => z (j.mpr v)⟩
  · have i := twin_over gp gq w ca
    have j := twin_over gp gq w cb
    have k := twin_over gp gq w cc
    rintro ⟨x,y,z⟩
    exact T.low ⟨j.mp x,fun v => y (k.mpr v),fun v => z (i.mpr v)⟩

#print axioms triangle_at
#print axioms trade_same
#print axioms trade_back
end KT84.Actual
