import PaintOf
import LensPut

/- TurnStep. Near the vertex v the points T v + a before it and T v + b
   after it are taken with T large. Other edges cut the two arcs alike,
   because they cut the arc to v alike. Edge i and edge i+1 cut them
   exactly once in all if o lies on different sides of the two edges. -/
namespace KT84.Turn
open KT84.Actual KT84.FaceII
open KT84.Arc (CutArc)
set_option maxHeartbeats 4000000

/-! ## Signs -/

def Agree (x y : Int) : Prop := x ≠ 0 ∧ y ≠ 0 ∧ (0 < x ↔ 0 < y)

theorem agree_symm {x y : Int} (h : Agree x y) : Agree y x := ⟨h.2.1,h.1,h.2.2.symm⟩

theorem late_up {b c : Int} (h : 0 < b) : Late (fun T => 0 < (T : Int)*b+c) := by
  refine ⟨c.natAbs+1,fun T t => ?_⟩
  have p := Int.mul_nonneg (show (0 : Int) ≤ (T : Int) by omega) (show 0 ≤ b-1 by omega)
  rw [Int.mul_sub,Int.mul_one] at p
  show 0 < (T : Int)*b+c
  omega

theorem late_agree {b c : Int} (h : b ≠ 0) : Late (fun T => Agree ((T : Int)*b+c) b) := by
  by_cases z : 0 < b
  · refine late_mono ?_ (late_up (c := c) z)
    intro T k
    exact ⟨by omega,h,fun _ => z,fun _ => k⟩
  · refine late_mono ?_ (late_up (b := -b) (c := -c) (by omega))
    intro T k
    rw [Int.mul_neg] at k
    exact ⟨by omega,h,fun w => by omega,fun w => absurd w z⟩

theorem late_weak {b c : Int} : Late (fun T => ((T : Int)*b+c < 0 → b ≤ 0) ∧
    (0 < (T : Int)*b+c → 0 ≤ b)) := by
  by_cases z : b = 0
  · exact late_of (fun T => ⟨fun _ => by omega,fun _ => by omega⟩)
  · refine late_mono ?_ (late_agree (c := c) z)
    intro T k
    obtain ⟨k1,k2,k3⟩ := k
    exact ⟨fun w => by omega,fun w => by omega⟩

theorem agree_scale {x y : Int} {n : Nat} (hn : 0 < n) (h : Agree x ((n : Int)*y)) :
    Agree x y := by
  obtain ⟨h1,h2,h3⟩ := h
  have e : (n : Int)*y = 1*((n : Int)*y) := (Int.one_mul _).symm
  have s := same_sign (y := (n : Int)) (a := 1) (u := y) (w := (n : Int)*y) (by omega)
    (by decide) e
  exact ⟨h1,fun z => h2 (by rw [z,Int.mul_zero]),h3.trans s.1.symm⟩

theorem opposite {n m : Nat} {x y : Int} (hn : 0 < n) (hm : 0 < m)
    (h : (n : Int)*x+(m : Int)*y = 0) : (0 < x ↔ y < 0) ∧ (x < 0 ↔ 0 < y) := by
  have e : (n : Int)*x = (m : Int)*(-y) := by
    rw [Int.mul_neg]
    omega
  have s := same_sign (y := (n : Int)) (a := (m : Int)) (u := x) (w := -y) (by omega)
    (by omega) e
  obtain ⟨s1,s2⟩ := s
  constructor <;> constructor <;> intro k <;> omega

/-! ## Vectors -/

theorem plus_swap (p q : V3) : plus p q = plus q p := by
  simp only [plus,V3.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> omega

theorem mix_swap (s t : Nat) (p q : V3) : mix s t p q = mix t s q p := plus_swap _ _

theorem mix_int {p q : Int} (hp : 0 ≤ p) (hq : 0 ≤ q) (a b : V3) :
    mix p.toNat q.toNat a b = line p q a b := by
  rw [mix_line,Int.toNat_of_nonneg hp,Int.toNat_of_nonneg hq]

theorem nil_cast : ((0 : Nat) : Int) = 0 := rfl

theorem mix_only (n : Nat) (p q : V3) : mix n 0 p q = smul (n : Int) p := by
  simp only [mix,plus,smul,nil_cast,Int.zero_mul,Int.add_zero]

theorem smul_none (p : V3) : smul 0 p = ⟨0,0,0⟩ := by
  simp [smul]

theorem smul_twice (s t : Int) (p : V3) : smul (s*t) p = smul s (smul t p) := by
  simp only [smul,V3.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> grind

theorem line_neg {s t s' t' : Int} {a b c d : V3} (h : line s t a b = line s' t' c d) :
    line (-s) (-t) a b = line (-s') (-t') c d := by
  simp only [line,plus,smul,V3.mk.injEq,Int.neg_mul] at h ⊢
  obtain ⟨h1,h2,h3⟩ := h
  refine ⟨?_,?_,?_⟩ <;> omega

theorem smul_neg {s p q : Int} {v a b : V3} (h : smul s v = line p q a b) :
    smul (-s) v = line (-p) (-q) a b := by
  simp only [line,plus,smul,V3.mk.injEq,Int.neg_mul] at h ⊢
  obtain ⟨h1,h2,h3⟩ := h
  refine ⟨?_,?_,?_⟩ <;> omega

theorem det_arm (o v d q : V3) (T : Nat) :
    det o (mix T 1 v d) q = (T : Int)*det o v q+det o d q := by
  simp only [det,mix,plus,smul,one_cast]
  grind

theorem det_tip (u w v d : V3) (T : Nat) :
    det u w (mix T 1 v d) = (T : Int)*det u w v+det u w d := by
  simp only [det,mix,plus,smul,one_cast]
  grind

theorem arm_own (o v d : V3) (T : Nat) : det o (mix T 1 v d) v = -det o v d := by
  simp only [det,mix,plus,smul,one_cast]
  grind

theorem tip_next (v a b : V3) (T : Nat) : det v b (mix T 1 v a) = -det v a b := by
  simp only [det,mix,plus,smul,one_cast]
  grind

theorem tip_last (v a b : V3) (T : Nat) : det a v (mix T 1 v b) = -det v a b := by
  simp only [det,mix,plus,smul,one_cast]
  grind

theorem tip_self (v a : V3) (T : Nat) : det a v (mix T 1 v a) = 0 := by
  simp only [det,mix,plus,smul,one_cast]
  grind

theorem tip_self' (v b : V3) (T : Nat) : det v b (mix T 1 v b) = 0 := by
  simp only [det,mix,plus,smul,one_cast]
  grind

theorem det_back_turn (o v a : V3) : det a v o = -det o v a := by
  simp only [det]
  grind

theorem det_first (u w : V3) : det u w u = 0 := by
  simp only [det]
  grind

theorem mark_front (o v b : V3) (s t : Nat) : det o v (mix s t v b) = (t : Int)*det o v b := by
  simp only [det,mix,plus,smul]
  grind

theorem mark_rear (o v a : V3) (s t : Nat) : det o v (mix s t a v) = (s : Int)*det o v a := by
  simp only [det,mix,plus,smul]
  grind

/-- The common point of the circles o y and u w. -/
theorem cross_line (o y u w : V3) : line (-det u w y) (det u w o) o y =
    line (det o y w) (-det o y u) u w := by
  have k := KT84.Arc.four u w o y
  rw [← KT84.Arc.det_roll o u w,← KT84.Arc.det_roll y u w] at k
  exact (plus_swap _ _).trans k

/-- A vector on the circle u w. -/
theorem ray {u w o v : V3} (D : det u w v = 0) : smul (det u w o) v =
    line (det o v w) (-det o v u) u w := by
  rw [KT84.Arc.cramer u w o v,D,KT84.Arc.det_roll o v w,KT84.Arc.det_roll o u v,
    KT84.Arc.det_turned o v u]
  simp [KT84.Arc.three,line,plus,smul]

theorem ray_next {o v a b : V3} (D : det v a b = 0) : smul (det o v a) b =
    line (det o b a) (det o v b) v a := by
  rw [KT84.Arc.cramer o v a b,← KT84.Arc.det_roll b v a,D]
  simp [KT84.Arc.three,line,plus,smul]

/-! ## Arcs that cross -/

theorem cut_of {o y u w : V3} {s t c e : Nat} (A0 : det u w o ≠ 0) (ps : 0 < s)
    (pt : 0 < t) (pc : 0 < c) (pe : 0 < e) (h : mix s t o y = mix c e u w) :
    CutArc o y u w ∧ (c : Int)*det o y u+(e : Int)*det o y w = 0 := by
  have own1 : det u w (mix c e u w) = 0 := det_own _ _ _ _
  have own2 : det o y (mix s t o y) = 0 := det_own _ _ _ _
  have e1 : (s : Int)*det u w o+(t : Int)*det u w y = 0 := by
    rw [← FaceII.det_mix,h]
    exact own1
  have e2 : (c : Int)*det o y u+(e : Int)*det o y w = 0 := by
    rw [← FaceII.det_mix,← h]
    exact own2
  have l : det (mix s t o y) y w = (s : Int)*det o y w := by
    simp only [det,mix,plus,smul]
    grind
  have r : det (mix c e u w) y w = -((c : Int)*det u w y) := by
    simp only [det,mix,plus,smul]
    grind
  have e3 : (s : Int)*det o y w+(c : Int)*det u w y = 0 := by
    rw [h,r] at l
    omega
  obtain ⟨g1,g2⟩ := opposite ps pt e1
  obtain ⟨g3,g4⟩ := opposite pc pe e2
  obtain ⟨g5,g6⟩ := opposite ps pc e3
  refine ⟨?_,e2⟩
  unfold KT84.Arc.CutArc
  omega

theorem cut_ex {o y u w : V3} (h : CutArc o y u w) : ∃ s t c e : Nat, 0 < s ∧ 0 < t ∧
    0 < c ∧ 0 < e ∧ mix s t o y = mix c e u w := by
  have k := cross_line o y u w
  rcases h with ⟨a1,a2,a3,a4⟩ | ⟨a1,a2,a3,a4⟩
  · refine ⟨(-det u w y).toNat,(det u w o).toNat,(det o y w).toNat,(-det o y u).toNat,
      by omega,by omega,by omega,by omega,?_⟩
    rw [mix_int (show 0 ≤ -det u w y by omega) (show 0 ≤ det u w o by omega),
      mix_int (show 0 ≤ det o y w by omega) (show 0 ≤ -det o y u by omega)]
    exact k
  · refine ⟨(det u w y).toNat,(-det u w o).toNat,(-det o y w).toNat,(det o y u).toNat,
      by omega,by omega,by omega,by omega,?_⟩
    rw [mix_int (show 0 ≤ det u w y by omega) (show 0 ≤ -det u w o by omega),
      mix_int (show 0 ≤ -det o y w by omega) (show 0 ≤ det o y u by omega)]
    have n := line_neg k
    rw [Int.neg_neg,Int.neg_neg] at n
    exact n

theorem no_cut {P : Knot} {m : Coat} {o y : V3} {j : Nat}
    (A0 : det (vert P j) (vert P (j+1)) o ≠ 0) (A1 : det (vert P j) (vert P (j+1)) y = 0) :
    ¬Cut P m o y j := by
  rintro ⟨s,t,c,e,ps,pt,pc,pe,hit,_⟩
  have arc := (cut_of A0 ps pt pc pe hit).1
  unfold KT84.Arc.CutArc at arc
  omega

theorem lever {a b c e x y : Int} (z : c*x+e*y = 0) : y*(b*c-e*a) = c*(a*x+b*y) := by
  have k : a*(c*x+e*y) = 0 := by rw [z,Int.mul_zero]
  grind

/-- A crossing of edge j is before the cut of the arc o y if the arc's
    circle has that crossing and the end of the edge on different sides. -/
theorem ahead_cut {P : Knot} {j k c e a b f g : Nat} {o y : V3} (cr : Crosses P j k)
    (pos : 0 < a+b) (h : Hit P j k a b f g) (pc : 0 < c)
    (z : (c : Int)*det o y (vert P j)+(e : Int)*det o y (vert P (j+1)) = 0)
    (nq : det o y (spot P j a b) ≠ 0) : Ahead P j c e (j,k) ↔
      (0 < det o y (vert P (j+1)) ↔ det o y (spot P j a b) < 0) := by
  rw [ahead_at cr pos h]
  have X : det o y (spot P j a b) =
      (a : Int)*det o y (vert P j)+(b : Int)*det o y (vert P (j+1)) :=
    FaceII.det_mix _ _ _ _ _ _
  obtain ⟨q,eq⟩ : ∃ q, det o y (spot P j a b) = q := ⟨_,rfl⟩
  obtain ⟨B0,e0⟩ : ∃ q, det o y (vert P j) = q := ⟨_,rfl⟩
  obtain ⟨B1,e1⟩ : ∃ q, det o y (vert P (j+1)) = q := ⟨_,rfl⟩
  rw [eq] at X nq ⊢
  rw [e0,e1] at X z
  rw [e1]
  have key : B1*(((b*c : Nat) : Int)-((e*a : Nat) : Int)) = (c : Int)*q := by
    rw [X,Int.natCast_mul,Int.natCast_mul]
    exact lever z
  have s := pos_mul_iff (show (0 : Int) < (c : Int) by omega) nq key
  have nd : ((b*c : Nat) : Int)-((e*a : Nat) : Int) ≠ 0 := by
    intro w
    rw [w,Int.mul_zero] at key
    exact Int.mul_ne_zero (show (c : Int) ≠ 0 by omega) nq key.symm
  have lt : b*c < e*a ↔ ¬0 < ((b*c : Nat) : Int)-((e*a : Nat) : Int) := by omega
  rw [lt]
  by_cases h1 : 0 < B1 <;> by_cases h2 : 0 < q
  · have h3 := (s.mp h2).mp h1
    exact ⟨fun n => absurd h3 n,fun n => by have := n.mp h1; omega⟩
  · have h3 : ¬0 < ((b*c : Nat) : Int)-((e*a : Nat) : Int) := fun w =>
      h2 (s.mpr ⟨fun _ => w,fun _ => h1⟩)
    exact ⟨fun _ => ⟨fun _ => by omega,fun _ => h1⟩,fun _ => h3⟩
  · have h3 : ¬0 < ((b*c : Nat) : Int)-((e*a : Nat) : Int) := fun w =>
      h1 ((s.mp h2).mpr w)
    exact ⟨fun _ => ⟨fun w => absurd w h1,fun w => by omega⟩,fun _ => h3⟩
  · have h3 : 0 < ((b*c : Nat) : Int)-((e*a : Nat) : Int) := by
      by_cases w : 0 < ((b*c : Nat) : Int)-((e*a : Nat) : Int)
      · exact w
      · exact absurd (s.mpr ⟨fun k => absurd k h1,fun k => absurd k w⟩) h2
    exact ⟨fun n => absurd h3 n,fun n => absurd (n.mpr (by omega)) h1⟩

/-! ## Places -/

theorem place_local {P : Knot} {j a b a' b' : Nat}
    (h : ∀ k, Crosses P j k → (Ahead P j a b (j,k) ↔ Ahead P j a' b' (j,k))) :
    place P j a b = place P j a' b' := by
  apply place_same
  rintro ⟨x,k⟩
  by_cases z : x = j
  · rw [z]
    by_cases cr : Crosses P j k
    · exact h k cr
    · exact ⟨fun q => absurd q.1 cr,fun q => absurd q.1 cr⟩
  · constructor
    · rintro ⟨cr,q | ⟨q,_⟩⟩
      · exact ⟨cr,Or.inl q⟩
      · exact absurd q z
    · rintro ⟨cr,q | ⟨q,_⟩⟩
      · exact ⟨cr,Or.inl q⟩
      · exact absurd q z

theorem place_next {P : Knot} {i a b a' b' : Nat}
    (all : ∀ k, Crosses P i k → Ahead P i a b (i,k))
    (none : ∀ k, ¬Ahead P (i+1) a' b' (i+1,k)) :
    place P i a b = place P (i+1) a' b' := by
  apply place_same
  rintro ⟨x,k⟩
  constructor
  · rintro ⟨cr,q | ⟨q,_⟩⟩
    · have q' : x < i := q
      exact ⟨cr,Or.inl (show x < i+1 by omega)⟩
    · have q' : x = i := q
      exact ⟨cr,Or.inl (show x < i+1 by omega)⟩
  · intro t
    rcases t.2 with q | ⟨q,_⟩
    · have q' : x < i+1 := q
      by_cases z : x = i
      · have cr : Crosses P x k := t.1
        rw [z] at cr ⊢
        exact all k cr
      · exact ⟨t.1,Or.inl (show x < i by omega)⟩
    · have q' : x = i+1 := q
      rw [q'] at t
      exact absurd t (none k)

/-- Arcs to y and y' that see edge j and its crossings alike. -/
theorem carry {P : Knot} {m : Coat} {o y y' : V3} {j : Nat}
    (A0 : det (vert P j) (vert P (j+1)) o ≠ 0)
    (g0 : Agree (det o y (vert P j)) (det o y' (vert P j)))
    (g1 : Agree (det o y (vert P (j+1))) (det o y' (vert P (j+1))))
    (g2 : Agree (det (vert P j) (vert P (j+1)) y) (det (vert P j) (vert P (j+1)) y'))
    (marks : ∀ k, Crosses P j k → ∃ a b f g : Nat, 0 < a+b ∧ Hit P j k a b f g ∧
      Agree (det o y (spot P j a b)) (det o y' (spot P j a b)))
    (h : Cut P m o y j) : Cut P m o y' j := by
  obtain ⟨s,t,c,e,ps,pt,pc,pe,hit,wl⟩ := h
  obtain ⟨arc,z⟩ := cut_of A0 ps pt pc pe hit
  obtain ⟨_,_,u0⟩ := g0
  obtain ⟨_,_,u1⟩ := g1
  obtain ⟨_,_,u2⟩ := g2
  have arc' : CutArc o y' (vert P j) (vert P (j+1)) := by
    unfold KT84.Arc.CutArc at arc ⊢
    omega
  obtain ⟨s',t',c',e',ps',pt',pc',pe',hit'⟩ := cut_ex arc'
  have z' := (cut_of A0 ps' pt' pc' pe' hit').2
  refine ⟨s',t',c',e',ps',pt',pc',pe',hit',?_⟩
  have same : place P j c e = place P j c' e' := by
    apply place_local
    intro k cr
    obtain ⟨a,b,f,g,pos,hh,w1,w2,w3⟩ := marks k cr
    have n : det o y (spot P j a b) < 0 ↔ det o y' (spot P j a b) < 0 := by omega
    rw [ahead_cut cr pos hh pc z w1,ahead_cut cr pos hh pc' z' w2,u1,n]
  rw [← same]
  exact wl

/-- One value for the place of every cut of edge j. -/
theorem cut_iff_arc {P : Knot} {m : Coat} {o y : V3} {j K : Nat}
    (A0 : det (vert P j) (vert P (j+1)) o ≠ 0)
    (same : ∀ c e : Nat, 0 < c →
      (c : Int)*det o y (vert P j)+(e : Int)*det o y (vert P (j+1)) = 0 →
      CutArc o y (vert P j) (vert P (j+1)) → place P j c e = K) :
    Cut P m o y j ↔ CutArc o y (vert P j) (vert P (j+1)) ∧ wall m K = true := by
  constructor
  · rintro ⟨s,t,c,e,ps,pt,pc,pe,hit,wl⟩
    obtain ⟨arc,z⟩ := cut_of A0 ps pt pc pe hit
    rw [same c e pc z arc] at wl
    exact ⟨arc,wl⟩
  · rintro ⟨arc,wl⟩
    obtain ⟨s,t,c,e,ps,pt,pc,pe,hit⟩ := cut_ex arc
    have z := (cut_of A0 ps pt pc pe hit).2
    refine ⟨s,t,c,e,ps,pt,pc,pe,hit,?_⟩
    rw [same c e pc z arc]
    exact wl

/-! ## Marks -/

theorem mark_vert {P : Knot} (gp : Generic P) (k : Nat) : Mark P (vert P k) := by
  have n := gp.enough
  exact Or.inl ⟨k%P.length,Nat.mod_lt _ (by omega),(vert_mod P k).symm⟩

theorem edge_free {P : Knot} (gp : Generic P) {j : Nat} (hj : j < P.length) :
    ¬Level (vert P j) (vert P (j+1)) := by
  rintro ⟨s,t,ne,e⟩
  have k := gp.arc j hj s t e
  omega

theorem level_swap {p q : V3} (h : Level p q) : Level q p := by
  obtain ⟨s,t,ne,e⟩ := h
  exact ⟨t,s,ne.symm,e.symm⟩

theorem level_of {P : Knot} {o p q : V3} (ap : Apart P o) (mp : Mark P p) (mq : Mark P q)
    (z : det o p q = 0) : Level p q :=
  Classical.byContradiction fun n => ap p q mp mq n z

theorem side_ne {P : Knot} {o : V3} (gp : Generic P) (ap : Apart P o) {j : Nat}
    (hj : j < P.length) : det (vert P j) (vert P (j+1)) o ≠ 0 := by
  rw [KT84.Arc.det_roll]
  exact ap _ _ (mark_vert gp j) (mark_vert gp (j+1)) (edge_free gp hj)

theorem off_circle {P : Knot} {o u w v q : V3} (gp : Generic P) (ap : Apart P o)
    (mv : Mark P v) (mq : Mark P q) (D : det u w v ≠ 0) (z : det u w q = 0) :
    det o v q ≠ 0 := by
  intro k
  obtain ⟨s,t,ne,e⟩ := level_of ap mv mq k
  have d := congrArg (det u w) e
  rw [KT84.Arc.det_scale'',KT84.Arc.det_scale'',z,Int.mul_zero] at d
  have s0 : s = 0 := (Int.mul_eq_zero.mp d).resolve_right D
  have t0 : t ≠ 0 := by omega
  apply mark_ne gp mq
  apply smul_nil t0
  rw [← e,s0,smul_none]

theorem level_both {p v d : V3} (np : p ≠ ⟨0,0,0⟩) (nv : v ≠ ⟨0,0,0⟩) (nd : d ≠ ⟨0,0,0⟩)
    (h1 : Level v p) (h2 : Level d p) : Level v d := by
  obtain ⟨s,t,n1,e1⟩ := h1
  obtain ⟨s',t',n2,e2⟩ := h2
  have t0 : t ≠ 0 := by
    intro z
    rw [z,smul_none] at e1
    exact nv (smul_nil (show s ≠ 0 by omega) e1)
  have t0' : t' ≠ 0 := by
    intro z
    rw [z,smul_none] at e2
    exact nd (smul_nil (show s' ≠ 0 by omega) e2)
  have s0 : s ≠ 0 := by
    intro z
    rw [z,smul_none] at e1
    exact np (smul_nil t0 e1.symm)
  refine ⟨t'*s,t*s',Or.inl (Int.mul_ne_zero t0' s0),?_⟩
  rw [smul_twice,e1,smul_twice t s' d,e2,← smul_twice,← smul_twice,Int.mul_comm]

/-! ## The vertex is on no other edge, and the edges do not fold -/

theorem no_ray {P : Knot} {i j A c e : Nat} (gp : Generic P) (hi : i+1 < P.length)
    (hj : j < P.length) (n1 : j ≠ i) (n2 : j ≠ i+1) (pA : 0 < A)
    (h : smul (A : Int) (vert P (i+1)) = mix c e (vert P j) (vert P (j+1))) : False := by
  have hit : Hit P (i+1) j A 0 c e := by
    show mix A 0 (vert P (i+1)) (vert P (i+1+1)) = _
    rw [mix_only]
    exact h
  rcases gp.meet (i+1) j A 0 c e hi hj (Ne.symm n2) (by omega) hit with cr | ⟨_,z,_⟩ | ⟨z,_⟩
  · obtain ⟨q1,q2,q3,q4⟩ := signs_nonzero ((crosses_sg P (i+1) j).mp cr).2.2
    have k := positive q1 q2 q3 q4 (by omega) hit
    omega
  · omega
  · by_cases lt : j+1 < P.length
    · rw [Nat.mod_eq_of_lt lt] at z
      omega
    · rw [show j+1 = P.length by omega,Nat.mod_self] at z
      omega

theorem hit_of {p q R : Int} {v a b : V3} (e : smul p b = line R q v a) (hp : 0 ≤ p)
    (hq : 0 ≤ q) : mix (-R).toNat p.toNat v b = mix q.toNat R.toNat a v := by
  have c1 : ((-R).toNat : Int) = (R.toNat : Int)-R := by omega
  simp only [mix,plus,smul,line,V3.mk.injEq] at e ⊢
  rw [c1,Int.toNat_of_nonneg hp,Int.toNat_of_nonneg hq]
  generalize (R.toNat : Int) = C
  obtain ⟨e1,e2,e3⟩ := e
  refine ⟨?_,?_,?_⟩ <;> grind

theorem no_fold {P : Knot} {i : Nat} {p q R : Int} (gp : Generic P) (hi : i+1 < P.length)
    (hp : 0 < p) (hq : 0 < q)
    (e : smul p (vert P (i+1+1)) = line R q (vert P (i+1)) (vert P i)) : False := by
  have n3 := gp.enough
  have hit : Hit P (i+1) i (-R).toNat p.toNat q.toNat R.toNat :=
    hit_of e (by omega) (by omega)
  rcases gp.meet (i+1) i _ _ _ _ hi (show i < P.length by omega) (show i+1 ≠ i by omega)
    (by omega) hit with cr | ⟨z,_⟩ | ⟨_,z,_⟩
  · obtain ⟨q1,q2,q3,q4⟩ := signs_nonzero ((crosses_sg P (i+1) i).mp cr).2.2
    have k := positive q1 q2 q3 q4 (by omega) hit
    omega
  · by_cases lt : i+1+1 < P.length
    · rw [Nat.mod_eq_of_lt lt] at z
      omega
    · rw [show i+1+1 = P.length by omega,Nat.mod_self] at z
      omega
  · omega

/-- If the two edges lie on one circle, they go on in the same direction. -/
theorem straight {P : Knot} {o : V3} {i : Nat} (gp : Generic P) (hi : i+1 < P.length)
    (hp : det o (vert P (i+1)) (vert P i) ≠ 0)
    (hq : det o (vert P (i+1)) (vert P (i+1+1)) ≠ 0)
    (D : det (vert P (i+1)) (vert P i) (vert P (i+1+1)) = 0) :
    ¬(0 < det o (vert P (i+1)) (vert P i) ↔ 0 < det o (vert P (i+1)) (vert P (i+1+1))) := by
  intro s
  have e := ray_next (o := o) D
  by_cases z : 0 < det o (vert P (i+1)) (vert P i)
  · exact no_fold gp hi z (s.mp z) e
  · have z' : ¬0 < det o (vert P (i+1)) (vert P (i+1+1)) := fun w => z (s.mpr w)
    exact no_fold gp hi (by omega) (by omega) (smul_neg e)

/-! ## Near the vertex -/

theorem near_edge {P : Knot} (m : Coat) {o : V3} (d : V3) {i j : Nat} (gp : Generic P)
    (ap : Apart P o) (hi : i+1 < P.length) (hj : j < P.length) (n1 : j ≠ i)
    (n2 : j ≠ i+1) : Late (fun T => (Cut P m o (mix T 1 (vert P (i+1)) d) j ↔
      Cut P m o (vert P (i+1)) j)) := by
  have mv := mark_vert gp (i+1)
  have A0 := side_ne gp ap hj
  by_cases D : det (vert P j) (vert P (j+1)) (vert P (i+1)) = 0
  · refine late_mono ?_ (late_and
      (late_weak (b := det o (vert P (i+1)) (vert P j)) (c := det o d (vert P j)))
      (late_weak (b := det o (vert P (i+1)) (vert P (j+1))) (c := det o d (vert P (j+1)))))
    intro T k
    obtain ⟨⟨k1,k2⟩,k3,k4⟩ := k
    refine ⟨fun h => ?_,fun h => absurd h (no_cut A0 D)⟩
    exfalso
    obtain ⟨s,t,c,e,ps,pt,pc,pe,hit,_⟩ := h
    have arc := (cut_of A0 ps pt pc pe hit).1
    have eq := ray (o := o) D
    rcases arc with ⟨a1,a2,a3,_⟩ | ⟨a1,a2,a3,_⟩
    · rw [det_arm] at a1 a2
      have b1 := k1 a1
      have b2 := k4 a2
      apply no_ray gp hi hj n1 n2 (A := (det (vert P j) (vert P (j+1)) o).toNat)
        (c := (det o (vert P (i+1)) (vert P (j+1))).toNat)
        (e := (-det o (vert P (i+1)) (vert P j)).toNat) (by omega)
      rw [Int.toNat_of_nonneg (show 0 ≤ det (vert P j) (vert P (j+1)) o by omega),
        mix_int b2 (show 0 ≤ -det o (vert P (i+1)) (vert P j) by omega)]
      exact eq
    · rw [det_arm] at a1 a2
      have b1 := k2 a1
      have b2 := k3 a2
      apply no_ray gp hi hj n1 n2 (A := (-det (vert P j) (vert P (j+1)) o).toNat)
        (c := (-det o (vert P (i+1)) (vert P (j+1))).toNat)
        (e := (det o (vert P (i+1)) (vert P j)).toNat) (by omega)
      rw [Int.toNat_of_nonneg (show 0 ≤ -det (vert P j) (vert P (j+1)) o by omega),
        mix_int (show 0 ≤ -det o (vert P (i+1)) (vert P (j+1)) by omega) b1]
      have n := smul_neg eq
      rw [Int.neg_neg] at n
      exact n
  · have marks : Late (fun T => ∀ k, k ∈ List.range P.length → Crosses P j k →
        ∃ a b f g : Nat, 0 < a+b ∧ Hit P j k a b f g ∧
          Agree (det o (mix T 1 (vert P (i+1)) d) (spot P j a b))
            (det o (vert P (i+1)) (spot P j a b))) := by
      refine late_list (f := fun k T => Crosses P j k →
        ∃ a b f g : Nat, 0 < a+b ∧ Hit P j k a b f g ∧
          Agree (det o (mix T 1 (vert P (i+1)) d) (spot P j a b))
            (det o (vert P (i+1)) (spot P j a b))) _ ?_
      intro k _
      by_cases cr : Crosses P j k
      · obtain ⟨_,_,⟨a,b,f,g,pa,pb,_,_,hh⟩,_⟩ := id cr
        have mq : Mark P (spot P j a b) := Or.inr ⟨j,k,a,b,f,g,cr,by omega,hh,rfl⟩
        have own : det (vert P j) (vert P (j+1)) (spot P j a b) = 0 := det_own _ _ _ _
        have nz := off_circle gp ap mv mq D own
        refine late_mono ?_ (late_agree (c := det o d (spot P j a b)) nz)
        intro T ag _
        refine ⟨a,b,f,g,by omega,hh,?_⟩
        rw [det_arm]
        exact ag
      · exact late_of (fun T c => absurd c cr)
    have nu := off_circle gp ap mv (mark_vert gp j) D (det_first _ _)
    have nw := off_circle gp ap mv (mark_vert gp (j+1)) D (det_last _ _)
    refine late_mono ?_ (late_and (late_agree (c := det o d (vert P j)) nu)
      (late_and (late_agree (c := det o d (vert P (j+1))) nw)
        (late_and (late_agree (c := det (vert P j) (vert P (j+1)) d) D) marks)))
    intro T k
    obtain ⟨g0,g1,g2,g3⟩ := k
    rw [← det_arm] at g0 g1
    rw [← det_tip] at g2
    constructor
    · exact carry A0 g0 g1 g2 (fun k cr => g3 k (List.mem_range.mpr cr.2.1) cr)
    · refine carry A0 (agree_symm g0) (agree_symm g1) (agree_symm g2) ?_
      intro k cr
      obtain ⟨a,b,f,g,pos,hh,ag⟩ := g3 k (List.mem_range.mpr cr.2.1) cr
      exact ⟨a,b,f,g,pos,hh,agree_symm ag⟩

theorem fair_late {P : Knot} {o v d : V3} (gp : Generic P) (ap : Apart P o) (mv : Mark P v)
    (md : Mark P d) (nl : ¬Level v d) : Late (fun T => Fair P o (mix T 1 v d)) := by
  have all : Late (fun T => ∀ q, q ∈ pts P → (∃ (p : V3) (l n : Int), Mark P p ∧ l ≠ 0 ∧
      n ≠ 0 ∧ smul l p = smul n q) → det o (mix T 1 v d) q ≠ 0) := by
    refine late_list (f := fun q T => (∃ (p : V3) (l n : Int), Mark P p ∧ l ≠ 0 ∧
      n ≠ 0 ∧ smul l p = smul n q) → det o (mix T 1 v d) q ≠ 0) _ ?_
    intro q _
    by_cases h : ∃ (p : V3) (l n : Int), Mark P p ∧ l ≠ 0 ∧ n ≠ 0 ∧ smul l p = smul n q
    · obtain ⟨p,l,n,mp,hl,hn,e⟩ := h
      have nz : det o v q ≠ 0 ∨ det o d q ≠ 0 := by
        by_cases z1 : det o v q = 0
        · refine Or.inr (fun z2 => ?_)
          have y1 : det o v p = 0 :=
            det_move (l := 1) (m := 1) (by decide) hl rfl e.symm z1
          have y2 : det o d p = 0 :=
            det_move (l := 1) (m := 1) (by decide) hl rfl e.symm z2
          exact nl (level_both (mark_ne gp mp) (mark_ne gp mv) (mark_ne gp md)
            (level_of ap mv mp y1) (level_of ap md mp y2))
        · exact Or.inl z1
      refine late_mono ?_ (late_line nz)
      intro T k _
      rw [det_arm]
      exact k
    · exact late_of (fun T k => absurd k h)
  refine late_mono ?_ all
  intro T k p mp z
  obtain ⟨q,l,n,hq,hl,hn,e⟩ := mark_rep mp
  exact k q hq ⟨p,l,n,mp,hl,hn,e⟩ (det_move (l := 1) (m := 1) (by decide) hn rfl e z)

/-! ## Counting -/

theorem count_one {p q : Nat → Bool} {i : Nat} (n : Nat) (hi : i < n)
    (same : ∀ j, j < n → j ≠ i → p j = q j) :
    (List.range n).countP p+(q i).toNat = (List.range n).countP q+(p i).toNat := by
  have low : ∀ n, n ≤ i → (∀ j, j < n → j ≠ i → p j = q j) →
      (List.range n).countP p = (List.range n).countP q := by
    intro n hn s
    apply List.countP_congr
    intro j hj
    have k := List.mem_range.mp hj
    rw [s j k (by omega)]
  induction n with
  | zero => omega
  | succ n ih =>
    have one : ∀ r : Nat → Bool, (List.range (n+1)).countP r =
        (List.range n).countP r+(r n).toNat := by
      intro r
      rw [List.range_succ,List.countP_append,List.countP_singleton]
      cases r n <;> rfl
    rw [one p,one q]
    by_cases z : i = n
    · have k := low n (by omega) (fun j hj => same j (by omega))
      rw [z,k]
      omega
    · have k := ih (by omega) (fun j hj => same j (by omega))
      rw [same n (by omega) (fun w => z w.symm)]
      omega

theorem count_two {p q : Nat → Bool} {i n : Nat} (hi : i+1 < n)
    (same : ∀ j, j < n → j ≠ i → j ≠ i+1 → p j = q j) (pi : p i = false)
    (qi : q (i+1) = false) : (List.range n).countP p+(q i).toNat =
      (List.range n).countP q+(p (i+1)).toNat := by
  obtain ⟨r,er⟩ : ∃ r : Nat → Bool, r = fun j => if j = i+1 then q j else p j := ⟨_,rfl⟩
  have r1 : r (i+1) = false := by
    rw [er]
    show (if i+1 = i+1 then q (i+1) else p (i+1)) = false
    rw [ite_eq_left rfl]
    exact qi
  have r2 : ∀ j, j ≠ i+1 → r j = p j := by
    intro j hj
    rw [er]
    show (if j = i+1 then q j else p j) = p j
    rw [ite_eq_right hj]
  have k1 := count_one (p := p) (q := r) (i := i+1) n hi (fun j _ hj => (r2 j hj).symm)
  have k2 := count_one (p := r) (q := q) (i := i) n (by omega) (by
    intro j hj ne
    by_cases z : j = i+1
    · rw [z,r1,qi]
    · rw [r2 j z]
      exact same j hj ne z)
  rw [r1] at k1
  rw [r2 i (by omega),pi] at k2
  have f : false.toNat = 0 := rfl
  rw [f] at k1 k2
  omega

theorem cutB_no {P : Knot} {m : Coat} {o x : V3} {j : Nat} (h : ¬Cut P m o x j) :
    cutB P m o x j = false := by
  cases k : cutB P m o x j
  · rfl
  · exact absurd ((cutB_iff P m o x j).mp k) h

theorem bit_keep : ∀ a : Bool, a = (a != (false != false)) := by decide
theorem bit_keep' : ∀ a : Bool, a = (a != (true != true)) := by decide
theorem bit_turn : ∀ a : Bool, (!a) = (a != (true != false)) := by decide
theorem bit_turn' : ∀ a : Bool, (!a) = (a != (false != true)) := by decide

theorem parity {W V : Nat} {c1 c2 : Bool} (h : W+c2.toNat = V+c1.toNat) :
    decide (W%2 = 1) = (decide (V%2 = 1) != (c1 != c2)) := by
  cases c1 <;> cases c2
  · have k : W+0 = V+0 := h
    have e : W = V := by omega
    rw [e]
    exact bit_keep _
  · have k : W+1 = V+0 := h
    have e : decide (W%2 = 1) = !decide (V%2 = 1) := flip_decide (by omega)
    rw [e]
    exact bit_turn' _
  · have k : W+0 = V+1 := h
    have e : decide (W%2 = 1) = !decide (V%2 = 1) := flip_decide (by omega)
    rw [e]
    exact bit_turn _
  · have k : W+1 = V+1 := h
    have e : W = V := by omega
    rw [e]
    exact bit_keep' _

theorem yes {c : Bool} {A : Prop} (j : c = true ↔ A ∧ true = true) (h : A) : c = true :=
  j.mpr ⟨h,rfl⟩

theorem no {c w : Bool} {A : Prop} (j : c = true ↔ A ∧ w = true) (h : ¬(A ∧ w = true)) :
    c = false := by
  cases c
  · rfl
  · exact absurd (j.mp rfl) h

/-- One of the two edges is cut exactly if o is on different sides. -/
theorem turn_bits {c1 c2 w : Bool} {p q D x y : Int}
    (i1 : c1 = true ↔ ((0 < p ∧ 0 < q ∧ 0 < D) ∨ (p < 0 ∧ q < 0 ∧ D < 0)) ∧ w = true)
    (i2 : c2 = true ↔ ((p < 0 ∧ q < 0 ∧ 0 < D) ∨ (0 < p ∧ 0 < q ∧ D < 0)) ∧ w = true)
    (hp : p ≠ 0) (hq : q ≠ 0) (hx : x = -p) (hy : y = q)
    (st : D = 0 → ¬(0 < p ↔ 0 < q)) :
    (c1 != c2) = ((decide (0 < x) != decide (0 < y)) && w) := by
  cases w
  · have h1 := no i1 (fun h => absurd h.2 (by decide))
    have h2 := no i2 (fun h => absurd h.2 (by decide))
    rw [h1,h2,Bool.and_false] <;> rfl
  · by_cases p1 : 0 < p <;> by_cases q1 : 0 < q
    · have hX : decide (0 < x) = false := decide_eq_false (by omega)
      have hY : decide (0 < y) = true := decide_eq_true (by omega)
      rcases Int.lt_trichotomy D 0 with d | d | d
      · have h1 := no i1 (fun h => by have := h.1; omega)
        have h2 := yes i2 (Or.inr ⟨p1,q1,d⟩)
        rw [h1,h2,hX,hY] <;> rfl
      · exact (st d ⟨fun _ => q1,fun _ => p1⟩).elim
      · have h1 := yes i1 (Or.inl ⟨p1,q1,d⟩)
        have h2 := no i2 (fun h => by have := h.1; omega)
        rw [h1,h2,hX,hY] <;> rfl
    · have hX : decide (0 < x) = false := decide_eq_false (by omega)
      have hY : decide (0 < y) = false := decide_eq_false (by omega)
      have h1 := no i1 (fun h => by have := h.1; omega)
      have h2 := no i2 (fun h => by have := h.1; omega)
      rw [h1,h2,hX,hY] <;> rfl
    · have hX : decide (0 < x) = true := decide_eq_true (by omega)
      have hY : decide (0 < y) = true := decide_eq_true (by omega)
      have h1 := no i1 (fun h => by have := h.1; omega)
      have h2 := no i2 (fun h => by have := h.1; omega)
      rw [h1,h2,hX,hY] <;> rfl
    · have hX : decide (0 < x) = true := decide_eq_true (by omega)
      have hY : decide (0 < y) = false := decide_eq_false (by omega)
      have p2 : p < 0 := by omega
      have q2 : q < 0 := by omega
      rcases Int.lt_trichotomy D 0 with d | d | d
      · have h1 := yes i1 (Or.inr ⟨p2,q2,d⟩)
        have h2 := no i2 (fun h => by have := h.1; omega)
        rw [h1,h2,hX,hY] <;> rfl
      · exact (st d ⟨fun w => absurd w p1,fun w => absurd w q1⟩).elim
      · have h1 := no i1 (fun h => by have := h.1; omega)
        have h2 := yes i2 (Or.inl ⟨p2,q2,d⟩)
        rw [h1,h2,hX,hY] <;> rfl

theorem turn_table : ∀ w S S' x s y : Bool,
    (((w != ((S != S') && x)) != ((S != s) && x)) != y) =
      ((w != ((S' != s) && x)) != y) := by
  intro w S S' x s y
  cases w <;> cases S <;> cases S' <;> cases x <;> cases s <;> cases y <;> rfl

/-! ## TurnStep -/

theorem turn_step : TurnStep := by
  intro P d m o gp rd ev ap i hi
  have n3 := gp.enough
  have hi0 : i < P.length := by omega
  have ma := mark_vert gp i
  have mv := mark_vert gp (i+1)
  have mb := mark_vert gp (i+1+1)
  have A1 := side_ne gp ap hi0
  have A2 := side_ne gp ap hi
  have lav := edge_free gp hi0
  have lvb := edge_free gp hi
  have lva : ¬Level (vert P (i+1)) (vert P i) := fun h => lav (level_swap h)
  have hP : det o (vert P (i+1)) (vert P i) ≠ 0 := ap _ _ mv ma lva
  have hQ : det o (vert P (i+1)) (vert P (i+1+1)) ≠ 0 := ap _ _ mv mb lvb
  have far : Late (fun T => ∀ j, j ∈ List.range P.length → j ≠ i → j ≠ i+1 →
      (Cut P m o (mix T 1 (vert P (i+1)) (vert P i)) j ↔
        Cut P m o (mix T 1 (vert P (i+1)) (vert P (i+1+1))) j)) := by
    refine late_list (f := fun j T => j ≠ i → j ≠ i+1 →
      (Cut P m o (mix T 1 (vert P (i+1)) (vert P i)) j ↔
        Cut P m o (mix T 1 (vert P (i+1)) (vert P (i+1+1))) j)) _ ?_
    intro j hj
    by_cases z : j = i ∨ j = i+1
    · refine late_of (fun T n1 n2 => ?_)
      exact absurd z (fun w => w.elim n1 n2)
    · have hj' := List.mem_range.mp hj
      refine late_mono ?_ (late_and
        (near_edge m (vert P i) gp ap hi hj' (fun w => z (Or.inl w)) (fun w => z (Or.inr w)))
        (near_edge m (vert P (i+1+1)) gp ap hi hj' (fun w => z (Or.inl w))
          (fun w => z (Or.inr w))))
      intro T k _ _
      exact k.1.trans k.2.symm
  have next : Late (fun T => ∀ k, k ∈ List.range P.length → Crosses P (i+1) k →
      ∃ a b f g : Nat, 0 < a ∧ 0 < b ∧ Hit P (i+1) k a b f g ∧ a < T ∧
        Agree (det o (mix T 1 (vert P (i+1)) (vert P i)) (spot P (i+1) a b))
          (det o (vert P (i+1)) (vert P (i+1+1)))) := by
    refine late_list (f := fun k T => Crosses P (i+1) k →
      ∃ a b f g : Nat, 0 < a ∧ 0 < b ∧ Hit P (i+1) k a b f g ∧ a < T ∧
        Agree (det o (mix T 1 (vert P (i+1)) (vert P i)) (spot P (i+1) a b))
          (det o (vert P (i+1)) (vert P (i+1+1)))) _ ?_
    intro k _
    by_cases cr : Crosses P (i+1) k
    · obtain ⟨_,_,⟨a,b,f,g,pa,pb,_,_,hh⟩,_⟩ := id cr
      have nz : (b : Int)*det o (vert P (i+1)) (vert P (i+1+1)) ≠ 0 :=
        Int.mul_ne_zero (by omega) hQ
      have big : Late (fun T => a < T) := ⟨a+1,fun T t => t⟩
      refine late_mono ?_ (late_and big
        (late_agree (c := det o (vert P i) (spot P (i+1) a b)) nz))
      intro T t _
      refine ⟨a,b,f,g,pa,pb,hh,t.1,agree_scale pb ?_⟩
      have e : det o (vert P (i+1)) (spot P (i+1) a b) =
          (b : Int)*det o (vert P (i+1)) (vert P (i+1+1)) := mark_front _ _ _ _ _
      rw [det_arm,e]
      exact t.2
    · exact late_of (fun T c => absurd c cr)
  have last : Late (fun T => ∀ k, k ∈ List.range P.length → Crosses P i k →
      ∃ a b f g : Nat, 0 < a ∧ 0 < b ∧ Hit P i k a b f g ∧ b < T ∧
        Agree (det o (mix T 1 (vert P (i+1)) (vert P (i+1+1))) (spot P i a b))
          (det o (vert P (i+1)) (vert P i))) := by
    refine late_list (f := fun k T => Crosses P i k →
      ∃ a b f g : Nat, 0 < a ∧ 0 < b ∧ Hit P i k a b f g ∧ b < T ∧
        Agree (det o (mix T 1 (vert P (i+1)) (vert P (i+1+1))) (spot P i a b))
          (det o (vert P (i+1)) (vert P i))) _ ?_
    intro k _
    by_cases cr : Crosses P i k
    · obtain ⟨_,_,⟨a,b,f,g,pa,pb,_,_,hh⟩,_⟩ := id cr
      have nz : (a : Int)*det o (vert P (i+1)) (vert P i) ≠ 0 :=
        Int.mul_ne_zero (by omega) hP
      have big : Late (fun T => b < T) := ⟨b+1,fun T t => t⟩
      refine late_mono ?_ (late_and big
        (late_agree (c := det o (vert P (i+1+1)) (spot P i a b)) nz))
      intro T t _
      refine ⟨a,b,f,g,pa,pb,hh,t.1,agree_scale pa ?_⟩
      have e : det o (vert P (i+1)) (spot P i a b) =
          (a : Int)*det o (vert P (i+1)) (vert P i) := mark_rear _ _ _ _ _
      rw [det_arm,e]
      exact t.2
    · exact late_of (fun T c => absurd c cr)
  obtain ⟨N,hN⟩ := late_and late_pos (late_and far (late_and next (late_and last
    (late_and (fair_late gp ap mv ma lva) (late_and (fair_late gp ap mv mb lvb)
      (late_and (late_agree (c := det o (vert P i) (vert P (i+1+1))) hQ)
        (late_agree (c := det o (vert P (i+1+1)) (vert P i)) hP)))))))
  obtain ⟨pN,hfar,hnext,hlast,fx,fy,gQ,gP⟩ := hN N (Nat.le_refl N)
  rw [← det_arm] at gQ gP
  have sx : spot P i 1 N = mix N 1 (vert P (i+1)) (vert P i) := mix_swap 1 N _ _
  have sy : spot P (i+1) N 1 = mix N 1 (vert P (i+1)) (vert P (i+1+1)) := rfl
  have all : ∀ k, Crosses P i k → Ahead P i 1 N (i,k) := by
    intro k cr
    obtain ⟨a,b,f,g,pa,pb,hh,lt,_⟩ := hlast k (List.mem_range.mpr cr.2.1) cr
    refine (ahead_at cr (by omega) hh).mpr ?_
    have u := Nat.le_mul_of_pos_right N pa
    omega
  have none : ∀ k, ¬Ahead P (i+1) N 1 (i+1,k) := by
    intro k h
    have cr : Crosses P (i+1) k := h.1
    obtain ⟨a,b,f,g,pa,pb,hh,lt,_⟩ := hnext k (List.mem_range.mpr cr.2.1) cr
    have q := (ahead_at cr (by omega) hh).mp h
    have u := Nat.le_mul_of_pos_right N pb
    have c := Nat.mul_comm b N
    omega
  have K : place P i 1 N = place P (i+1) N 1 := place_next all none
  have plainX : Plain P i 1 N := by
    refine ⟨hi0,Nat.one_pos,pN,?_⟩
    intro n k c e hn hk nk hit
    have u0 := Nat.mul_pos hn pN
    rcases gp.meet i k _ _ _ _ hi0 hk (Ne.symm nk) (by omega) hit with cr | ⟨_,z,_⟩ | ⟨_,z,_⟩
    · obtain ⟨a,b,f,g,pa,pb,hh,lt,_⟩ := hlast k (List.mem_range.mpr hk) cr
      obtain ⟨_,_,r⟩ := ratio_hits cr (show 0 < a+b by omega) (by omega) hh hit
      rw [Nat.mul_one] at r
      have u1 := Nat.mul_lt_mul_of_pos_left lt hn
      have u2 := Nat.mul_le_mul_right (n*N) (show 1 ≤ a by omega)
      omega
    · omega
    · omega
  have plainY : Plain P (i+1) N 1 := by
    refine ⟨hi,pN,Nat.one_pos,?_⟩
    intro n k c e hn hk nk hit
    have u0 := Nat.mul_pos hn pN
    rcases gp.meet (i+1) k _ _ _ _ hi hk (Ne.symm nk) (by omega) hit with
      cr | ⟨_,z,_⟩ | ⟨_,z,_⟩
    · obtain ⟨a,b,f,g,pa,pb,hh,lt,_⟩ := hnext k (List.mem_range.mpr hk) cr
      obtain ⟨_,_,r⟩ := ratio_hits cr (show 0 < a+b by omega) (by omega) hh hit
      rw [Nat.mul_one,Nat.mul_comm a n] at r
      have u1 := Nat.mul_lt_mul_of_pos_left lt hn
      have u2 := Nat.mul_le_mul_left (n*N) (show 1 ≤ b by omega)
      omega
    · omega
    · omega
  /- the two cuts near the vertex -/
  have cutX : Cut P m o (mix N 1 (vert P (i+1)) (vert P i)) (i+1) ↔
      CutArc o (mix N 1 (vert P (i+1)) (vert P i)) (vert P (i+1)) (vert P (i+1+1)) ∧
        wall m (place P (i+1) N 1) = true := by
    apply cut_iff_arc A2
    intro c e pc z _
    apply place_local
    intro k cr
    obtain ⟨a,b,f,g,pa,pb,hh,_,w1,w2,w3⟩ := hnext k (List.mem_range.mpr cr.2.1) cr
    obtain ⟨v1,v2,v3⟩ := gQ
    rw [ahead_cut cr (show 0 < a+b by omega) hh pc z w1]
    constructor
    · intro q
      exfalso
      omega
    · intro q
      exact absurd q (none k)
  have cutY : Cut P m o (mix N 1 (vert P (i+1)) (vert P (i+1+1))) i ↔
      CutArc o (mix N 1 (vert P (i+1)) (vert P (i+1+1))) (vert P i) (vert P (i+1)) ∧
        wall m (place P (i+1) N 1) = true := by
    rw [← K]
    apply cut_iff_arc A1
    intro c e pc z arc
    apply place_local
    intro k cr
    obtain ⟨a,b,f,g,pa,pb,hh,_,w1,w2,w3⟩ := hlast k (List.mem_range.mpr cr.2.1) cr
    obtain ⟨v1,v2,v3⟩ := gP
    rw [ahead_cut cr (show 0 < a+b by omega) hh pc z w1]
    unfold KT84.Arc.CutArc at arc
    constructor
    · intro _
      exact all k cr
    · intro _
      omega
  have arcX : CutArc o (mix N 1 (vert P (i+1)) (vert P i)) (vert P (i+1))
      (vert P (i+1+1)) ↔
      (0 < det o (vert P (i+1)) (vert P i) ∧ 0 < det o (vert P (i+1)) (vert P (i+1+1)) ∧
        0 < det (vert P (i+1)) (vert P i) (vert P (i+1+1))) ∨
      (det o (vert P (i+1)) (vert P i) < 0 ∧ det o (vert P (i+1)) (vert P (i+1+1)) < 0 ∧
        det (vert P (i+1)) (vert P i) (vert P (i+1+1)) < 0) := by
    obtain ⟨v1,v2,v3⟩ := gQ
    unfold KT84.Arc.CutArc
    rw [arm_own,tip_next,KT84.Arc.det_roll o (vert P (i+1)) (vert P (i+1+1))]
    constructor
    · intro h
      omega
    · intro h
      omega
  have arcY : CutArc o (mix N 1 (vert P (i+1)) (vert P (i+1+1))) (vert P i)
      (vert P (i+1)) ↔
      (det o (vert P (i+1)) (vert P i) < 0 ∧ det o (vert P (i+1)) (vert P (i+1+1)) < 0 ∧
        0 < det (vert P (i+1)) (vert P i) (vert P (i+1+1))) ∨
      (0 < det o (vert P (i+1)) (vert P i) ∧ 0 < det o (vert P (i+1)) (vert P (i+1+1)) ∧
        det (vert P (i+1)) (vert P i) (vert P (i+1+1)) < 0) := by
    obtain ⟨v1,v2,v3⟩ := gP
    unfold KT84.Arc.CutArc
    rw [arm_own,tip_last,det_back_turn o (vert P (i+1)) (vert P i)]
    constructor
    · intro h
      omega
    · intro h
      omega
  have count := count_two
    (p := cutB P m o (mix N 1 (vert P (i+1)) (vert P i)))
    (q := cutB P m o (mix N 1 (vert P (i+1)) (vert P (i+1+1)))) hi (by
      intro j hj n1 n2
      apply bool_of
      rw [cutB_iff,cutB_iff]
      exact hfar j (List.mem_range.mpr hj) n1 n2)
    (cutB_no (no_cut A1 (tip_self _ _ _))) (cutB_no (no_cut A2 (tip_self' _ _ _)))
  rw [← walls_cut,← walls_cut] at count
  have bits := turn_bits
    ((cutB_iff P m o (mix N 1 (vert P (i+1)) (vert P i)) (i+1)).trans
      (cutX.trans (and_congr arcX Iff.rfl)))
    ((cutB_iff P m o (mix N 1 (vert P (i+1)) (vert P (i+1+1))) i).trans
      (cutY.trans (and_congr arcY Iff.rfl)))
    hP hQ (det_back_turn o (vert P (i+1)) (vert P i))
    (KT84.Arc.det_roll o (vert P (i+1)) (vert P (i+1+1))) (straight gp hi hP hQ)
  have par := parity count
  rw [bits] at par
  refine ⟨1,N,N,1,plainX,?_,plainY,?_,?_⟩
  · rw [sx]
    exact fx
  · rw [sy]
    exact fy
  · intro s
    unfold gauge found
    rw [sx,sy,K,par]
    exact turn_table _ _ _ _ _ _

#print axioms near_edge
#print axioms fair_late
#print axioms turn_step
end KT84.Turn
