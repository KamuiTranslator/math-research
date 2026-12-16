import KT84Moves_K82
import KT84Read_K98

/- KT03 R25 K102. Two pictures whose crossings correspond, with the same
   height, hand and order, have the same word up to Same. First use: the
   start of the trip moves, and all vertices are multiplied by m. -/
namespace KT84.Actual
open H7.Raw H7.Raw.Local KT84.Surface
set_option maxHeartbeats 4000000

/-! ## 1. Signs at a crossing -/

abbrev Pat (P : Knot) (i j : Nat) : Prop :=
  d1 P i j < 0 ∧ 0 < d2 P i j ∧ 0 < d1 P j i ∧ d2 P j i < 0

theorem crosses_pat (P : Knot) (i j : Nat) :
    Crosses P i j ↔ i < P.length ∧ j < P.length ∧ (Pat P i j ∨ Pat P j i) := by
  rw [crosses_sg]
  constructor
  · rintro ⟨hi,hj,g⟩
    refine ⟨hi,hj,?_⟩
    rcases g with ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩
    · exact Or.inl ⟨a,b,c,d⟩
    · exact Or.inr ⟨c,d,a,b⟩
  · rintro ⟨hi,hj,g⟩
    refine ⟨hi,hj,?_⟩
    rcases g with ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩
    · exact Or.inl ⟨a,b,c,d⟩
    · exact Or.inr ⟨c,d,a,b⟩

theorem pos_scale {k : Int} (hk : 0 < k) (x : Int) :
    (0 < k*x ↔ 0 < x) ∧ (k*x < 0 ↔ x < 0) := by
  rcases Int.lt_trichotomy x 0 with h | h | h
  · have p := Int.mul_neg_of_pos_of_neg hk h
    constructor <;> constructor <;> intro _ <;> omega
  · have p : k*x = 0 := by rw [h,Int.mul_zero]
    constructor <;> constructor <;> intro _ <;> omega
  · have p := Int.mul_pos hk h
    constructor <;> constructor <;> intro _ <;> omega

def gap (P : Knot) (i j : Nat) : Int := d1 P i j - d2 P i j

theorem over_gap {P : Knot} {a b : Nat} (cr : Crosses P a b) :
    Over P a b ↔ (gap P b a).natAbs < (gap P a b).natAbs := by
  rw [over_iff]
  have w : weight P a b = (gap P b a).natAbs ∧ weight P b a = (gap P a b).natAbs := by
    unfold weight gap
    rcases ((crosses_pat P a b).mp cr).2.2 with ⟨p,q,r,s⟩ | ⟨p,q,r,s⟩
    · constructor <;> omega
    · constructor <;> omega
  rw [w.1,w.2]
  exact ⟨fun h => h.2,fun h => ⟨cr,h⟩⟩

/-- The sign of lead tells which of two crossings on edge i comes first. -/
def lead (P : Knot) (i j k : Nat) : Int := d1 P j i*d2 P k i - d1 P k i*d2 P j i

theorem lead_turn (P : Knot) (i j k : Nat) : lead P i k j = -lead P i j k := by
  unfold lead
  omega

theorem early_lead {P : Knot} {i j k : Nat} (cj : Crosses P i j) (ck : Crosses P i k) :
    (Pat P i j → Pat P i k → (Earlier P i j k ↔ 0 < lead P i j k)) ∧
    (Pat P j i → Pat P k i → (Earlier P i j k ↔ 0 < lead P i j k)) ∧
    (Pat P i j → Pat P k i → (Earlier P i j k ↔ lead P i j k < 0)) ∧
    (Pat P j i → Pat P i k → (Earlier P i j k ↔ lead P i j k < 0)) := by
  rw [early_iff cj ck,← Int.natAbs_mul,← Int.natAbs_mul]
  unfold lead
  refine ⟨?_,?_,?_,?_⟩
  · rintro ⟨_,_,a,b⟩ ⟨_,_,c,d⟩
    have p := Int.mul_neg_of_pos_of_neg a d
    have q := Int.mul_neg_of_pos_of_neg c b
    constructor <;> intro _ <;> omega
  · rintro ⟨a,b,_,_⟩ ⟨c,d,_,_⟩
    have p := Int.mul_neg_of_neg_of_pos a d
    have q := Int.mul_neg_of_neg_of_pos c b
    constructor <;> intro _ <;> omega
  · rintro ⟨_,_,a,b⟩ ⟨c,d,_,_⟩
    have p := Int.mul_pos a d
    have q := Int.mul_pos_of_neg_of_neg c b
    constructor <;> intro _ <;> omega
  · rintro ⟨a,b,_,_⟩ ⟨_,_,c,d⟩
    have p := Int.mul_pos_of_neg_of_neg a d
    have q := Int.mul_pos c b
    constructor <;> intro _ <;> omega

theorem early_carry {P Q : Knot} {i j k i' j' k' : Nat} (cj : Crosses P i j)
    (ck : Crosses P i k) (cj' : Crosses Q i' j') (ck' : Crosses Q i' k')
    (j1 : Pat P i j → Pat Q i' j') (j2 : Pat P j i → Pat Q j' i')
    (k1 : Pat P i k → Pat Q i' k') (k2 : Pat P k i → Pat Q k' i')
    (up : 0 < lead P i j k → 0 < lead Q i' j' k')
    (down : lead P i j k < 0 → lead Q i' j' k' < 0) (h : Earlier P i j k) :
    Earlier Q i' j' k' := by
  obtain ⟨a1,a2,a3,a4⟩ := early_lead cj ck
  obtain ⟨b1,b2,b3,b4⟩ := early_lead cj' ck'
  rcases ((crosses_pat P i j).mp cj).2.2 with p | p <;>
    rcases ((crosses_pat P i k).mp ck).2.2 with q | q
  · exact (b1 (j1 p) (k1 q)).mpr (up ((a1 p q).mp h))
  · exact (b3 (j1 p) (k2 q)).mpr (down ((a3 p q).mp h))
  · exact (b4 (j2 p) (k1 q)).mpr (down ((a4 p q).mp h))
  · exact (b2 (j2 p) (k2 q)).mpr (up ((a2 p q).mp h))

/-! ## 2. Corresponding crossings -/

/-- The crossing (a,b) of P looks like the crossing (a',b') of Q. -/
structure Match (P Q : Knot) (a b a' b' : Nat) : Prop where
  pat : Pat P a b → Pat Q a' b'
  tap : Pat P b a → Pat Q b' a'
  gaps : ∃ k : Int, 0 < k ∧ gap Q a' b' = k*gap P a b ∧ gap Q b' a' = k*gap P b a

theorem match_swap {P Q : Knot} {a b a' b' : Nat} (m : Match P Q a b a' b') :
    Match P Q b a b' a' := by
  obtain ⟨k,hk,x,y⟩ := m.gaps
  exact ⟨m.tap,m.pat,k,hk,y,x⟩

theorem match_cross {P Q : Knot} {a b a' b' : Nat} (m : Match P Q a b a' b')
    (ha : a' < Q.length) (hb : b' < Q.length) (cr : Crosses P a b) : Crosses Q a' b' := by
  rw [crosses_pat]
  refine ⟨ha,hb,?_⟩
  rcases ((crosses_pat P a b).mp cr).2.2 with p | p
  · exact Or.inl (m.pat p)
  · exact Or.inr (m.tap p)

theorem match_over {P Q : Knot} {a b a' b' : Nat} (m : Match P Q a b a' b')
    (cr : Crosses P a b) (cq : Crosses Q a' b') (o : Over P a b) : Over Q a' b' := by
  obtain ⟨k,hk,x,y⟩ := m.gaps
  have lt := (over_gap cr).mp o
  rw [over_gap cq,x,y,Int.natAbs_mul,Int.natAbs_mul]
  exact (Nat.mul_lt_mul_left (show 0 < k.natAbs by omega)).mpr lt

theorem match_hand {P Q : Knot} {a b a' b' : Nat} (m : Match P Q a b a' b')
    (cr : Crosses P a b) : 0 < d2 Q a' b' ↔ 0 < d2 P a b := by
  rcases ((crosses_pat P a b).mp cr).2.2 with p | p
  · exact ⟨fun _ => p.2.1,fun _ => (m.pat p).2.1⟩
  · have u := p.2.2.2
    have v := (m.tap p).2.2.2
    constructor <;> intro _ <;> omega

/-- g a b is the edge of Q that carries the visit (a,b) of P. -/
structure Twin (P Q : Knot) (g : Nat → Nat → Nat) : Prop where
  up : ∀ a b, Crosses P a b → Crosses Q (g a b) (g b a)
  over : ∀ a b, Over P a b → Over Q (g a b) (g b a)
  hand : ∀ a b, Crosses P a b → (0 < d2 Q (g a b) (g b a) ↔ 0 < d2 P a b)
  inj : ∀ a b c e, Crosses P a b → Crosses P c e → g a b = g c e → g b a = g e c →
    a = c ∧ b = e
  onto : ∀ x y, Crosses Q x y → ∃ a b, Crosses P a b ∧ g a b = x ∧ g b a = y

def visit (g : Nat → Nat → Nat) (s : Nat × Nat) : Nat × Nat := (g s.1 s.2,g s.2 s.1)

theorem twin_of {P Q : Knot} {g : Nat → Nat → Nat}
    (lt : ∀ a b, Crosses P a b → g a b < Q.length)
    (mat : ∀ a b, Crosses P a b → Match P Q a b (g a b) (g b a))
    (inj : ∀ a b c e, Crosses P a b → Crosses P c e → g a b = g c e → g b a = g e c →
      a = c ∧ b = e)
    (onto : ∀ x y, Crosses Q x y → ∃ a b, Crosses P a b ∧ g a b = x ∧ g b a = y) :
    Twin P Q g := by
  have up : ∀ a b, Crosses P a b → Crosses Q (g a b) (g b a) := fun a b c =>
    match_cross (mat a b c) (lt a b c) (lt b a (crosses_symm c)) c
  exact ⟨up,fun a b o => match_over (mat a b o.1) o.1 (up a b o.1) o,
    fun a b c => match_hand (mat a b c) c,inj,onto⟩

theorem twin_same {P Q : Knot} {d e : Diagram} {t t' : List (Nat × Nat)}
    {n n' g : Nat → Nat → Nat} (gp : Generic P) (gq : Generic Q) (w : Twin P Q g)
    (l : Log P d t n) (l' : Log Q e t' n') (o : Turned t' (t.map (visit g))) :
    Same d e := by
  have back : Orbit (decode e) ((t.map (visit g)).map (letter Q n')) := by
    rw [word gq l']
    exact turned_orbit o _
  have main : Orbit (decode d) ((t.map (visit g)).map (letter Q n')) := by
    rw [word gp l,List.map_map]
    have eq : t.map (letter Q n' ∘ visit g) = t.map (fun s =>
        (⟨n' (g s.1 s.2) (g s.2 s.1),(letter P n s).over,(letter P n s).hand⟩ : Visit)) := by
      apply List.map_congr_left
      intro s hs
      have cr := (l.mem s).mp hs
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
    refine pattern t (fun s => n s.1 s.2) (fun s => n' (g s.1 s.2) (g s.2 s.1))
      (fun s => (letter P n s).over) (fun s => (letter P n s).hand) ?_
    intro s hs u hu
    have cs := (l.mem s).mp hs
    have cu := (l.mem u).mp hu
    have left := name_iff l cs cu
    have right := name_iff l' (s := (g s.1 s.2,g s.2 s.1)) (u := (g u.1 u.2,g u.2 u.1))
      (w.up _ _ cs) (w.up _ _ cu)
    constructor
    · intro h
      apply right.mpr
      rcases left.mp h with ⟨x,y⟩ | ⟨x,y⟩
      · refine Or.inl ⟨?_,?_⟩
        · show g s.1 s.2 = g u.1 u.2
          rw [x,y]
        · show g s.2 s.1 = g u.2 u.1
          rw [x,y]
      · refine Or.inr ⟨?_,?_⟩
        · show g s.1 s.2 = g u.2 u.1
          rw [x,y]
        · show g s.2 s.1 = g u.1 u.2
          rw [x,y]
    · intro h
      apply left.mpr
      rcases right.mp h with ⟨x,y⟩ | ⟨x,y⟩
      · have x' : g s.1 s.2 = g u.1 u.2 := x
        have y' : g s.2 s.1 = g u.2 u.1 := y
        exact Or.inl (w.inj _ _ _ _ cs cu x' y')
      · have x' : g s.1 s.2 = g u.2 u.1 := x
        have y' : g s.2 s.1 = g u.1 u.2 := y
        exact Or.inr (w.inj _ _ _ _ cs (crosses_symm cu) x' y')
  refine ⟨Orbit.chain main (Orbit.sym back),?_⟩
  have a := turned_length o
  rw [List.length_map] at a
  have b := l.two
  have c := l'.two
  omega

theorem turned_self {α : Type} (l : List α) : Turned l l := ⟨l,[],by simp,by simp⟩

theorem visit_inj {P Q : Knot} {g : Nat → Nat → Nat} (w : Twin P Q g) {a b : Nat × Nat}
    (ca : Crosses P a.1 a.2) (cb : Crosses P b.1 b.2) (e : visit g a = visit g b) :
    a = b := by
  have e1 : g a.1 a.2 = g b.1 b.2 := congrArg Prod.fst e
  have e2 : g a.2 a.1 = g b.2 b.1 := congrArg Prod.snd e
  obtain ⟨x,y⟩ := w.inj _ _ _ _ ca cb e1 e2
  exact Prod.ext x y

theorem visit_onto {P Q : Knot} {g : Nat → Nat → Nat} (w : Twin P Q g) {x : Nat × Nat}
    (c : Crosses Q x.1 x.2) : ∃ s : Nat × Nat, Crosses P s.1 s.2 ∧ visit g s = x := by
  obtain ⟨a,b,ca,x1,x2⟩ := w.onto _ _ c
  exact ⟨(a,b),ca,Prod.ext x1 x2⟩

/-- The same order along the trip: the same word. -/
theorem twin_reads {P Q : Knot} {d e : Diagram} {g : Nat → Nat → Nat} (gp : Generic P)
    (gq : Generic Q) (w : Twin P Q g) (inc : ∀ s u : Nat × Nat, Crosses P s.1 s.2 →
      Crosses P u.1 u.2 → Before P s u → Before Q (visit g s) (visit g u))
    (r : Reads P d) (r' : Reads Q e) : Same d e := by
  obtain ⟨t,n,l⟩ := log_of r
  obtain ⟨t',n',l'⟩ := log_of r'
  have left : ∀ x, x ∈ t.map (visit g) → Crosses Q x.1 x.2 := by
    intro x hx
    obtain ⟨s,hs,h⟩ := List.mem_map.mp hx
    rw [← h]
    exact w.up _ _ ((l.mem s).mp hs)
  have eq : t.map (visit g) = t' := by
    refine sorted_unique (r := Before Q) ?_ l'.nodup ?_ l'.sort ?_ ?_
    · exact map_nodup l.nodup (fun a ha b hb h =>
        visit_inj w ((l.mem a).mp ha) ((l.mem b).mp hb) h)
    · exact map_sorted l.sort (fun a ha b hb h =>
        inc a b ((l.mem a).mp ha) ((l.mem b).mp hb) h)
    · intro x
      constructor
      · intro hx
        exact (l'.mem x).mpr (left x hx)
      · intro hx
        obtain ⟨s,cs,h⟩ := visit_onto w ((l'.mem x).mp hx)
        exact List.mem_map.mpr ⟨s,(l.mem s).mpr cs,h⟩
    · intro x hx y hy
      exact before_asym (left x hx) (left y hy)
  refine twin_same gp gq w l l' ?_
  rw [eq]
  exact turned_self t'

/-! ## 3. Equal signs for all triples -/

structure Grow (P Q : Knot) (g : Nat → Nat) (k : Int) : Prop where
  pos : 0 < k
  one : ∀ a b, d1 Q (g a) (g b) = k*d1 P a b
  two : ∀ a b, d2 Q (g a) (g b) = k*d2 P a b
  lt : ∀ a, a < P.length → g a < Q.length
  inj : ∀ a b, a < P.length → b < P.length → g a = g b → a = b
  onto : ∀ x, x < Q.length → ∃ a, a < P.length ∧ g a = x

theorem grow_pat {P Q : Knot} {g : Nat → Nat} {k : Int} (w : Grow P Q g k) (a b : Nat) :
    Pat Q (g a) (g b) ↔ Pat P a b := by
  unfold Pat
  rw [w.one a b,w.two a b,w.one b a,w.two b a,(pos_scale w.pos _).2,(pos_scale w.pos _).1,
    (pos_scale w.pos _).1,(pos_scale w.pos _).2]

theorem grow_twin {P Q : Knot} {g : Nat → Nat} {k : Int} (w : Grow P Q g k) :
    Twin P Q (fun a _ => g a) := by
  refine twin_of ?_ ?_ ?_ ?_
  · intro a _ c
    exact w.lt a c.1
  · intro a b _
    refine ⟨(grow_pat w a b).mpr,(grow_pat w b a).mpr,k,w.pos,?_,?_⟩
    · show d1 Q (g a) (g b) - d2 Q (g a) (g b) = k*(d1 P a b - d2 P a b)
      rw [w.one,w.two,Int.mul_sub]
    · show d1 Q (g b) (g a) - d2 Q (g b) (g a) = k*(d1 P b a - d2 P b a)
      rw [w.one,w.two,Int.mul_sub]
  · intro a b c e h h' x y
    exact ⟨w.inj a c h.1 h'.1 x,w.inj b e h.2.1 h'.2.1 y⟩
  · intro x y h
    obtain ⟨a,ha,ea⟩ := w.onto x h.1
    obtain ⟨b,hb,eb⟩ := w.onto y h.2.1
    refine ⟨a,b,?_,ea,eb⟩
    rw [← ea,← eb,crosses_pat,grow_pat w,grow_pat w] at h
    rw [crosses_pat]
    exact ⟨ha,hb,h.2.2⟩

theorem grow_early {P Q : Knot} {g : Nat → Nat} {k : Int} (w : Grow P Q g k)
    {i j l : Nat} (cj : Crosses P i j) (cl : Crosses P i l) (h : Earlier P i j l) :
    Earlier Q (g i) (g j) (g l) := by
  have tw := grow_twin w
  have e : lead Q (g i) (g j) (g l) = (k*k)*lead P i j l := by
    unfold lead
    rw [w.one,w.two,w.one,w.two]
    grind
  have kk := Int.mul_pos w.pos w.pos
  refine early_carry cj cl (tw.up i j cj) (tw.up i l cl) (grow_pat w i j).mpr
    (grow_pat w j i).mpr (grow_pat w i l).mpr (grow_pat w l i).mpr ?_ ?_ h
  · intro x
    rw [e]
    exact (pos_scale kk _).1.mpr x
  · intro x
    rw [e]
    exact (pos_scale kk _).2.mpr x

/-! ## 4. Multiplying all vertices -/

theorem vert_scaled (m : Nat) (P : Knot) (k : Nat) :
    vert (scaled m P) k = smul (m : Int) (vert P k) := by
  unfold vert scaled
  rw [List.length_map,List.getElem?_map]
  cases P[k % P.length]? with
  | none =>
    show (⟨0,0,0⟩ : V3) = smul (m : Int) ⟨0,0,0⟩
    simp [smul]
  | some a => rfl

theorem det_cube (a b c : V3) (m : Int) :
    det (smul m a) (smul m b) (smul m c) = m*m*m*det a b c := by
  simp only [det,smul]
  grind

theorem size_grow (m : Nat) (P : Knot) (pos : 0 < m) :
    Grow P (scaled m P) (fun a => a) ((m : Int)*(m : Int)*(m : Int)) := by
  have hm : (0 : Int) < (m : Int) := by omega
  have len : (scaled m P).length = P.length := by
    simp [scaled]
  refine ⟨Int.mul_pos (Int.mul_pos hm hm) hm,?_,?_,?_,?_,?_⟩
  · intro a b
    show det (vert (scaled m P) a) (vert (scaled m P) (a+1)) (vert (scaled m P) b) = _
    rw [vert_scaled,vert_scaled,vert_scaled,det_cube] <;> rfl
  · intro a b
    show det (vert (scaled m P) a) (vert (scaled m P) (a+1)) (vert (scaled m P) (b+1)) = _
    rw [vert_scaled,vert_scaled,vert_scaled,det_cube] <;> rfl
  · intro a h
    rw [len]
    exact h
  · intro a b _ _ h
    exact h
  · intro x h
    rw [len] at h
    exact ⟨x,h,rfl⟩

theorem size_same {P : Knot} {m : Nat} {d e : Diagram} (pos : 0 < m) (gp : Generic P)
    (gq : Generic (scaled m P)) (r : Reads P d) (r' : Reads (scaled m P) e) :
    Same d e := by
  have w := size_grow m P pos
  refine twin_reads gp gq (grow_twin w) ?_ r r'
  intro s u cs cu h
  rcases h with h | ⟨h,k⟩
  · exact Or.inl h
  · refine Or.inr ⟨h,?_⟩
    rw [← h] at cu
    exact grow_early w cs cu k

/-! ## 5. Another start of the trip -/

theorem vert_turn (A B : Knot) (pos : 0 < A.length+B.length) (k : Nat) :
    vert (B++A) k = vert (A++B) (k+A.length) := by
  have l1 : (B++A).length = A.length+B.length := by
    rw [List.length_append]
    omega
  have l2 : (A++B).length = A.length+B.length := List.length_append
  unfold vert
  rw [l1,l2,← Nat.mod_add_mod k (A.length+B.length) A.length]
  have r := Nat.mod_lt k pos
  generalize k % (A.length+B.length) = q at r ⊢
  by_cases h : q < B.length
  · rw [Nat.mod_eq_of_lt (show q+A.length < A.length+B.length by omega),
      List.getElem?_append_left h,
      List.getElem?_append_right (show A.length ≤ q+A.length by omega),Nat.add_sub_cancel]
  · rw [Nat.mod_eq_sub_mod (show q+A.length ≥ A.length+B.length by omega),
      Nat.mod_eq_of_lt (show q+A.length-(A.length+B.length) < A.length+B.length by omega),
      List.getElem?_append_right (show B.length ≤ q by omega),
      List.getElem?_append_left (show q+A.length-(A.length+B.length) < A.length by omega),
      show q+A.length-(A.length+B.length) = q-B.length by omega]

theorem vert_round (P : Knot) (k : Nat) : vert P (k+P.length) = vert P k := by
  unfold vert
  rw [Nat.add_mod_right]

/-- Edge a of A++B as an edge of B++A. -/
def wheel (x y a : Nat) : Nat := if a < x then a+y else a-x

theorem wheel_vert (A B : Knot) (pos : 0 < A.length+B.length) (a : Nat) :
    vert (B++A) (wheel A.length B.length a) = vert (A++B) a ∧
    vert (B++A) (wheel A.length B.length a+1) = vert (A++B) (a+1) := by
  have l2 : (A++B).length = A.length+B.length := List.length_append
  rw [vert_turn A B pos,vert_turn A B pos]
  unfold wheel
  by_cases h : a < A.length
  · rw [ite_eq_left h,show a+B.length+A.length = a+(A++B).length by omega,
      show a+B.length+1+A.length = a+1+(A++B).length by omega]
    exact ⟨vert_round _ _,vert_round _ _⟩
  · rw [ite_eq_right h,show a-A.length+A.length = a by omega,
      show a-A.length+1+A.length = a+1 by omega]
    exact ⟨rfl,rfl⟩

theorem turn_grow (A B : Knot) (pos : 0 < A.length+B.length) :
    Grow (A++B) (B++A) (wheel A.length B.length) 1 := by
  have l1 : (B++A).length = A.length+B.length := by
    rw [List.length_append]
    omega
  have l2 : (A++B).length = A.length+B.length := List.length_append
  refine ⟨by decide,?_,?_,?_,?_,?_⟩
  · intro a b
    unfold d1
    rw [(wheel_vert A B pos a).1,(wheel_vert A B pos a).2,(wheel_vert A B pos b).1,
      Int.one_mul]
  · intro a b
    unfold d2
    rw [(wheel_vert A B pos a).1,(wheel_vert A B pos a).2,(wheel_vert A B pos b).2,
      Int.one_mul]
  · intro a h
    rw [l2] at h
    rw [l1]
    unfold wheel
    split <;> omega
  · intro a b ha hb h
    rw [l2] at ha hb
    unfold wheel at h
    split at h <;> split at h <;> omega
  · intro x h
    rw [l1] at h
    by_cases k : x < B.length
    · refine ⟨x+A.length,by omega,?_⟩
      unfold wheel
      rw [ite_eq_right (show ¬x+A.length < A.length by omega)]
      omega
    · refine ⟨x-B.length,by omega,?_⟩
      unfold wheel
      rw [ite_eq_left (show x-B.length < A.length by omega)]
      omega

theorem join_unique {α : Type} {r : α → α → Prop} {l x y : List α} (nl : l.Nodup)
    (sl : l.Pairwise r) (nx : x.Nodup) (ny : y.Nodup) (sx : x.Pairwise r)
    (sy : y.Pairwise r) (across : ∀ a, a ∈ x → ∀ b, b ∈ y → a ≠ b ∧ r a b)
    (mem : ∀ z, z ∈ l ↔ z ∈ x ∨ z ∈ y)
    (asym : ∀ a, a ∈ l → ∀ b, b ∈ l → r a b → ¬r b a) : l = x++y := by
  refine sorted_unique nl ?_ sl ?_ ?_ asym
  · exact List.pairwise_append.mpr ⟨nx,ny,fun a ha b hb => (across a ha b hb).1⟩
  · exact List.pairwise_append.mpr ⟨sx,sy,fun a ha b hb => (across a ha b hb).2⟩
  · intro z
    rw [mem z,List.mem_append]

def early_part (x : Nat) (s : Nat × Nat) : Bool := decide (s.1 < x)

theorem part_yes (x : Nat) (s : Nat × Nat) : early_part x s = true ↔ s.1 < x := by
  unfold early_part
  exact decide_eq_true_iff

theorem part_no (x : Nat) (s : Nat × Nat) : (!early_part x s) = true ↔ ¬s.1 < x := by
  rw [← part_yes]
  cases early_part x s <;> decide

theorem turn_same {A B : Knot} {d e : Diagram} (gp : Generic (A++B))
    (gq : Generic (B++A)) (r : Reads (A++B) d) (r' : Reads (B++A) e) : Same d e := by
  have l2 : (A++B).length = A.length+B.length := List.length_append
  have pos : 0 < A.length+B.length := by
    have := gp.enough
    omega
  have w := turn_grow A B pos
  have tw := grow_twin w
  obtain ⟨t,n,l⟩ := log_of r
  obtain ⟨t',n',l'⟩ := log_of r'
  let f : Nat × Nat → Nat × Nat := visit (fun a _ => wheel A.length B.length a)
  have f1 : ∀ s : Nat × Nat, (f s).1 = wheel A.length B.length s.1 := fun _ => rfl
  obtain ⟨t1,h1⟩ : ∃ x, t.filter (early_part A.length) = x := ⟨_,rfl⟩
  obtain ⟨t2,h2⟩ : ∃ x, t.filter (fun s => !early_part A.length s) = x := ⟨_,rfl⟩
  have m1 : ∀ s, s ∈ t1 ↔ s ∈ t ∧ s.1 < A.length := by
    intro s
    rw [← h1,List.mem_filter,part_yes]
  have m2 : ∀ s, s ∈ t2 ↔ s ∈ t ∧ ¬s.1 < A.length := by
    intro s
    rw [← h2,List.mem_filter,part_no]
  have n1 : t1.Nodup := by
    rw [← h1]
    exact filter_nodup _ l.nodup
  have n2 : t2.Nodup := by
    rw [← h2]
    exact filter_nodup _ l.nodup
  have s1 : t1.Pairwise (Before (A++B)) := by
    rw [← h1]
    exact List.Pairwise.filter _ l.sort
  have s2 : t2.Pairwise (Before (A++B)) := by
    rw [← h2]
    exact List.Pairwise.filter _ l.sort
  have cut : t = t1++t2 := by
    refine join_unique l.nodup l.sort n1 n2 s1 s2 ?_ ?_ ?_
    · intro a ha b hb
      have x := ((m1 a).mp ha).2
      have y := ((m2 b).mp hb).2
      refine ⟨?_,Or.inl (by omega)⟩
      intro z
      rw [z] at x
      exact y x
    · intro z
      rw [m1,m2]
      constructor
      · intro h
        by_cases k : z.1 < A.length
        · exact Or.inl ⟨h,k⟩
        · exact Or.inr ⟨h,k⟩
      · intro h
        rcases h with h | h
        · exact h.1
        · exact h.1
    · intro a ha b hb
      exact before_asym ((l.mem a).mp ha) ((l.mem b).mp hb)
  have keep : ∀ a b : Nat × Nat, a ∈ t → b ∈ t → (a.1 < A.length ↔ b.1 < A.length) →
      Before (A++B) a b → Before (B++A) (f a) (f b) := by
    intro a b ha hb side h
    have ca := (l.mem a).mp ha
    have cb := (l.mem b).mp hb
    rcases h with h | ⟨h,k⟩
    · refine Or.inl ?_
      rw [f1,f1]
      unfold wheel
      by_cases x : a.1 < A.length
      · rw [ite_eq_left x,ite_eq_left (side.mp x)]
        omega
      · rw [ite_eq_right x,ite_eq_right (fun y => x (side.mpr y))]
        omega
    · refine Or.inr ⟨?_,?_⟩
      · rw [f1,f1,h]
      · rw [← h] at cb
        exact grow_early w ca cb k
  have inj : ∀ a b : Nat × Nat, a ∈ t → b ∈ t → f a = f b → a = b := by
    intro a b ha hb h
    exact visit_inj tw ((l.mem a).mp ha) ((l.mem b).mp hb) h
  have cut' : t' = t2.map f++t1.map f := by
    refine join_unique l'.nodup l'.sort ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact map_nodup n2 (fun a ha b hb h => inj a b ((m2 a).mp ha).1 ((m2 b).mp hb).1 h)
    · exact map_nodup n1 (fun a ha b hb h => inj a b ((m1 a).mp ha).1 ((m1 b).mp hb).1 h)
    · refine map_sorted s2 ?_
      intro a ha b hb h
      have x := (m2 a).mp ha
      have y := (m2 b).mp hb
      exact keep a b x.1 y.1 ⟨fun z => absurd z x.2,fun z => absurd z y.2⟩ h
    · refine map_sorted s1 ?_
      intro a ha b hb h
      have x := (m1 a).mp ha
      have y := (m1 b).mp hb
      exact keep a b x.1 y.1 ⟨fun _ => y.2,fun _ => x.2⟩ h
    · intro a ha b hb
      obtain ⟨u,hu,eu⟩ := List.mem_map.mp ha
      obtain ⟨v,hv,ev⟩ := List.mem_map.mp hb
      have x := (m2 u).mp hu
      have y := (m1 v).mp hv
      have cu := ((l.mem u).mp x.1).1
      rw [l2] at cu
      have lt : a.1 < b.1 := by
        rw [← eu,← ev,f1,f1]
        unfold wheel
        rw [ite_eq_right x.2,ite_eq_left y.2]
        have := x.2
        omega
      refine ⟨?_,Or.inl lt⟩
      intro z
      rw [z] at lt
      exact Nat.lt_irrefl _ lt
    · intro z
      constructor
      · intro h
        obtain ⟨s,cs,es⟩ := visit_onto tw ((l'.mem z).mp h)
        have hs := (l.mem s).mpr cs
        by_cases k : s.1 < A.length
        · exact Or.inr (List.mem_map.mpr ⟨s,(m1 s).mpr ⟨hs,k⟩,es⟩)
        · exact Or.inl (List.mem_map.mpr ⟨s,(m2 s).mpr ⟨hs,k⟩,es⟩)
      · intro h
        have all : ∃ s, s ∈ t ∧ f s = z := by
          rcases h with h | h
          · obtain ⟨s,hs,es⟩ := List.mem_map.mp h
            exact ⟨s,((m2 s).mp hs).1,es⟩
          · obtain ⟨s,hs,es⟩ := List.mem_map.mp h
            exact ⟨s,((m1 s).mp hs).1,es⟩
        obtain ⟨s,hs,es⟩ := all
        rw [← es]
        exact (l'.mem (f s)).mpr (tw.up _ _ ((l.mem s).mp hs))
    · intro a ha b hb
      exact before_asym ((l'.mem a).mp ha) ((l'.mem b).mp hb)
  refine twin_same gp gq tw l l' ?_
  refine ⟨t2.map f,t1.map f,cut',?_⟩
  show t.map f = _
  rw [cut,List.map_append]

#print axioms twin_reads
#print axioms size_same
#print axioms turn_same
end KT84.Actual
