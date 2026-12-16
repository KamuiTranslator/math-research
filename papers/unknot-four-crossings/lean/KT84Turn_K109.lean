import KT84Tint_K108b

/- KT03 R27 K109. Second part of Paint: one edge j against the triangle with
   the corners o, b and c. Here b is a point of edge i and c an end of edge i.
   turn tells how often the arc from the start of j to a point of j passes
   the side b c or the corner c. No bits of a coat occur in this file. -/
namespace KT84.Ray
open H7.Raw H7.Raw.Local KT84.Surface KT84.Actual KT84.Tint
open KT84.Arc (CutArc Alike Within Off bit arc_open arc_side arc_corner cut_scale
  cut_comm cut_back cramer three wedge_b wedge_c det_roll det_turned det_scale'')
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

/-! ## 1. Four rules for an arc x y -/

/-- Sides o b and o c, counted mod 2. -/
def half (o b c x y : V3) : Bool := decide (CutArc x y o b) != decide (CutArc x y o c)

def turn (o b c x y : V3) : Bool :=
  half o b c x y != (decide (Within o b c x) != decide (Within o b c y))

theorem bit_bool (p : Prop) [Decidable p] : bit p = (decide p).toNat := by
  unfold bit
  by_cases h : p
  · rw [ite_eq_left h,decide_eq_true h] <;> rfl
  · rw [ite_eq_right h,decide_eq_false h] <;> rfl

theorem five : ∀ a b c d e : Bool,
    (a.toNat+b.toNat+c.toNat+d.toNat+e.toNat)%2 = 0 → ((a != c) != (d != e)) = b := by
  decide

theorem four : ∀ a b c d : Bool, (a.toNat+b.toNat+c.toNat+d.toNat)%2 = 0 →
    ((a != b) != (false != c)) = d := by
  decide

theorem trio : ∀ a b c : Bool, (a.toNat+b.toNat+c.toNat)%2 = 0 →
    ((a != false) != (false != b)) = c := by
  decide

theorem cut_flip (x y c o : V3) : CutArc x y c o ↔ CutArc x y o c :=
  (cut_comm x y c o).trans ((cut_back c o x y).trans (cut_comm o c x y))

theorem flat_out {o b c x : V3} (h : det x b c = 0) : ¬Within o b c x := by
  rintro ⟨w,_⟩
  rw [h] at w
  rcases w with ⟨a,_⟩ | ⟨a,_⟩
  · exact absurd a (Int.lt_irrefl 0)
  · exact absurd a (Int.lt_irrefl 0)

theorem rule_off {o b c x y : V3} (hD : det o b c ≠ 0) (hx : Off o b c x) (hy : Off o b c y)
    (h : det x y o ≠ 0) (cb : KT84.Arc.Clear x y b) (cc : KT84.Arc.Clear x y c) :
    turn o b c x y = decide (CutArc x y b c) := by
  have k := arc_open o b c x y hD hx hy h cb cc
  simp only [bit_bool] at k
  have e : decide (CutArc x y c o) = decide (CutArc x y o c) :=
    decide_eq_decide.mpr (cut_flip x y c o)
  rw [e] at k
  exact five _ _ _ _ _ k

theorem rule_side {o b c x y : V3} {k s t : Int} (hD : det o b c ≠ 0) (hk : 0 < k)
    (e : smul k x = line s t b c)
    (st : (s ≠ 0 ∧ t ≠ 0) ∨ (s = 0 ∧ t < 0) ∨ (t = 0 ∧ s < 0)) (hy : Off o b c y)
    (h : det x y o ≠ 0) :
    turn o b c x y = decide ((0 < s ∧ 0 < t) ∧ Alike (det y b c) (det o b c)) := by
  have e' : plus (smul s b) (smul t c) = smul k x := e.symm
  have h' : det (plus (smul s b) (smul t c)) y o ≠ 0 := by
    rw [e',det_scale]
    exact Int.mul_ne_zero (by omega) h
  have w := arc_side o b c y s t hD hy st h'
  simp only [bit_bool] at w
  rw [e'] at w
  have e1 : decide (CutArc (smul k x) y o b) = decide (CutArc x y o b) :=
    decide_eq_decide.mpr (cut_scale hk x y o b)
  have e2 : decide (CutArc (smul k x) y c o) = decide (CutArc x y o c) :=
    decide_eq_decide.mpr ((cut_scale hk x y c o).trans (cut_flip x y c o))
  rw [e1,e2] at w
  have z : det x b c = 0 := by
    have q := congrArg (fun v => det v b c) e
    have q : det (smul k x) b c = det (line s t b c) b c := q
    rw [det_scale,← det_roll (line s t b c) b c,det_line,det_back,det_last] at q
    have q : k*det x b c = 0 := by omega
    rcases Int.mul_eq_zero.mp q with u | u
    · omega
    · exact u
  have wx : decide (Within o b c x) = false := decide_eq_false (flat_out z)
  unfold turn half
  rw [wx]
  exact four _ _ _ _ w

theorem rule_corner {o b c y : V3} (hD : det o b c ≠ 0) (hy : Off o b c y) :
    turn o b c c y = decide (Alike (det y b c) (det o b c) ∧ Alike (det o y c) (det o b c)) := by
  have w := arc_corner o b c y hD hy
  simp only [bit_bool] at w
  have wx : decide (Within o b c c) = false := decide_eq_false (flat_out (det_back c b))
  have cx : decide (CutArc c y o c) = false := by
    apply decide_eq_false
    have z := det_back c y
    unfold CutArc
    rw [z]
    rintro (⟨_,q,_⟩ | ⟨_,q,_⟩)
    · exact absurd q (Int.lt_irrefl 0)
    · exact absurd q (Int.lt_irrefl 0)
  unfold turn half
  rw [wx,cx]
  exact trio _ _ _ w

theorem rule_flat {o b c x y : V3} (hD : det o b c ≠ 0) (hx : det x b c = 0)
    (hy : det y b c = 0) : turn o b c x y = false := by
  have q1 := wedge_b o b c x y
  have q2 := wedge_c o b c x y
  rw [hx,hy,Int.zero_mul,Int.mul_zero] at q1 q2
  have z1 : det x y b = 0 := by
    have q : det o b c*det x y b = 0 := by omega
    exact (Int.mul_eq_zero.mp q).resolve_left hD
  have z2 : det x y c = 0 := by
    have q : det o b c*det x y c = 0 := by omega
    exact (Int.mul_eq_zero.mp q).resolve_left hD
  have c1 : decide (CutArc x y o b) = false := by
    apply decide_eq_false
    unfold CutArc
    rw [z1]
    rintro (⟨_,q,_⟩ | ⟨_,q,_⟩)
    · exact absurd q (Int.lt_irrefl 0)
    · exact absurd q (Int.lt_irrefl 0)
  have c2 : decide (CutArc x y o c) = false := by
    apply decide_eq_false
    unfold CutArc
    rw [z2]
    rintro (⟨_,q,_⟩ | ⟨_,q,_⟩)
    · exact absurd q (Int.lt_irrefl 0)
    · exact absurd q (Int.lt_irrefl 0)
  unfold turn half
  rw [c1,c2,decide_eq_false (flat_out (o := o) hx),decide_eq_false (flat_out (o := o) hy)] <;>
    rfl

theorem turn_symm (o b c x y : V3) : turn o b c x y = turn o b c y x := by
  unfold turn half
  have e1 : decide (CutArc x y o b) = decide (CutArc y x o b) :=
    decide_eq_decide.mpr (cut_back x y o b)
  have e2 : decide (CutArc x y o c) = decide (CutArc y x o c) :=
    decide_eq_decide.mpr (cut_back x y o c)
  rw [e1,e2]
  generalize decide (Within o b c x) = u
  generalize decide (Within o b c y) = v
  generalize (decide (CutArc y x o b) != decide (CutArc y x o c)) = w
  revert u v w
  decide

/-! ## 2. A point on an arc a b against the arc o q -/

def Opp (u v : Int) : Prop := (u < 0 ∧ 0 < v) ∨ (0 < u ∧ v < 0)

instance (u v : Int) : Decidable (Opp u v) := by
  unfold Opp
  infer_instance

theorem det_mix (p q a b : V3) (x y : Nat) :
    det p q (mix x y a b) = (x : Int)*det p q a+(y : Int)*det p q b := by
  rw [mix_line,det_line]

theorem det_on (a b o : V3) (x y : Nat) : det a (mix x y a b) o = (y : Int)*det a b o := by
  simp only [det,mix,plus,smul]
  grind

theorem cut_mid {a b o q : V3} {x y : Nat} (hy : 0 < y) :
    CutArc a (mix x y a b) o q ↔ CutArc a b o q ∧ Opp (det o q a) (det o q (mix x y a b)) := by
  have py : (0 : Int) < (y : Int) := by omega
  have s1 := pos_scale py (det a b o)
  have s2 := pos_scale py (det a b q)
  have s3 := pos_scale py (det o q b)
  have nx : (0 : Int) ≤ (x : Int) := by omega
  have u1 : 0 < det o q a → 0 ≤ (x : Int)*det o q a := fun h =>
    Int.mul_nonneg nx (Int.le_of_lt h)
  have u2 : det o q a < 0 → (x : Int)*det o q a ≤ 0 := by
    intro h
    have k := Int.mul_nonneg nx (show 0 ≤ -det o q a by omega)
    rw [Int.mul_neg] at k
    omega
  unfold CutArc Opp
  rw [det_on,det_on,det_mix]
  constructor
  · intro h
    rcases h with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩
    · have v := u1 h3
      exact ⟨Or.inl ⟨s1.2.mp h1,s2.1.mp h2,h3,s3.2.mp (by omega)⟩,Or.inr ⟨h3,h4⟩⟩
    · have v := u2 h3
      exact ⟨Or.inr ⟨s1.1.mp h1,s2.2.mp h2,h3,s3.1.mp (by omega)⟩,Or.inl ⟨h3,h4⟩⟩
  · rintro ⟨h,k⟩
    rcases h with ⟨h1,h2,h3,_⟩ | ⟨h1,h2,h3,_⟩
    · refine Or.inl ⟨s1.2.mpr h1,s2.1.mpr h2,h3,?_⟩
      rcases k with ⟨k,_⟩ | ⟨_,k⟩
      · omega
      · exact k
    · refine Or.inr ⟨s1.1.mpr h1,s2.2.mpr h2,h3,?_⟩
      rcases k with ⟨_,k⟩ | ⟨k,_⟩
      · exact k
      · omega

/-- (c,e) is the zero of a linear function with the values A and B at the
    ends. The point (x,y) lies before it if the value there has the sign of A. -/
theorem before_cut {A B : Int} {c e x y : Nat} (hc : 0 < c) (he : 0 < e) (hA : A ≠ 0)
    (z : (c : Int)*A+(e : Int)*B = 0) (ne : (x : Int)*A+(y : Int)*B ≠ 0) :
    y*c < e*x ↔ ¬Opp A ((x : Int)*A+(y : Int)*B) := by
  have r : (e : Int)*B = -((c : Int)*A) := by omega
  have eq : A*((e : Int)*(x : Int)-(y : Int)*(c : Int)) =
      (e : Int)*((x : Int)*A+(y : Int)*B) := by
    have s : (e : Int)*((x : Int)*A+(y : Int)*B) =
        (e : Int)*(x : Int)*A+(y : Int)*((e : Int)*B) := by grind
    rw [s,r]
    grind
  have hw : (e : Int)*(x : Int)-(y : Int)*(c : Int) ≠ 0 := by
    intro w
    rw [w,Int.mul_zero] at eq
    rcases Int.mul_eq_zero.mp eq.symm with u | u
    · omega
    · exact ne u
  have s := (sign_three (show (0 : Int) < (e : Int) by omega) hA hw eq).2
  have c1 : ((y*c : Nat) : Int) = (y : Int)*(c : Int) := Int.natCast_mul _ _
  have c2 : ((e*x : Nat) : Int) = (e : Int)*(x : Int) := Int.natCast_mul _ _
  have k : y*c < e*x ↔ 0 < (e : Int)*(x : Int)-(y : Int)*(c : Int) := by
    constructor <;> intro h <;> omega
  rw [k,s]
  unfold Opp
  generalize (x : Int)*A+(y : Int)*B = E at ne ⊢
  constructor
  · intro h
    omega
  · intro h
    omega

/-- The open arcs o q and a b meet if and only if the signs say so. -/
theorem meet_iff {a b o q : V3} (w : det a b o ≠ 0) :
    (∃ s t c e : Nat, 0 < s ∧ 0 < t ∧ 0 < c ∧ 0 < e ∧ mix s t o q = mix c e a b) ↔
      CutArc a b o q := by
  constructor
  · rintro ⟨s,t,c,e,hs,ht,hc,he,h⟩
    have wide : det a b q ≠ 0 := by
      intro z
      have k := congrArg (det a b) h
      rw [det_mix,det_mix,det_back,det_last,z] at k
      have k : (s : Int)*det a b o = 0 := by omega
      rcases Int.mul_eq_zero.mp k with u | u
      · omega
      · exact w u
    have h' : line (c : Int) (e : Int) a b = line (s : Int) (t : Int) o q := Eq.symm h
    exact signs_of (by omega) (by omega) (by omega) (by omega) h' wide
  · intro h
    obtain ⟨s,t,u,v,hs,ht,hu,hv,e⟩ := of_signs (a := a) (b := b) (c := o) (d := q) h
    exact ⟨u,v,s,t,hu,hv,hs,ht,e.symm⟩

/-! ## 3. Points of the polygon -/

theorem smul_mix (k : Int) (x y : Nat) (a b : V3) :
    smul k (mix x y a b) = line (k*(x : Int)) (k*(y : Int)) a b := by
  simp only [line,mix,plus,smul,V3.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> grind

theorem spot_low (P : Knot) (j : Nat) : spot P j 1 0 = vert P j := by
  unfold spot
  generalize vert P j = u
  generalize vert P (j+1) = v
  cases u
  cases v
  simp only [mix,plus,smul,V3.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> omega

theorem spot_top (P : Knot) (j : Nat) : spot P j 0 1 = vert P (j+1) := by
  unfold spot
  generalize vert P j = u
  generalize vert P (j+1) = v
  cases u
  cases v
  simp only [mix,plus,smul,V3.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> omega

def cp (P : Knot) (j k : Nat) : V3 := spot P j (px P j k) (py P j k)

theorem cp_symm {P : Knot} {j k : Nat} (cr : Crosses P j k) : cp P j k = cp P k j :=
  cross_hit cr

theorem mark_vert {P : Knot} (gp : Generic P) (k : Nat) : Mark P (vert P k) :=
  Or.inl ⟨k%P.length,Nat.mod_lt _ (by have := gp.enough; omega),(vert_mod P k).symm⟩

theorem mark_cross {P : Knot} {j k : Nat} (cr : Crosses P j k) : Mark P (cp P j k) := by
  have p := cross_pos cr
  exact Or.inr ⟨j,k,px P j k,py P j k,px P k j,py P k j,cr,by omega,cross_hit cr,rfl⟩

/-- o off every edge, b on edge i and fair, c the end t of edge i. -/
structure Stage (P : Knot) (o : V3) (i a b t : Nat) : Prop where
  gp : Generic P
  ap : Apart P o
  pl : Plain P i a b
  fa : Fair P o (spot P i a b)
  tip : t = i ∨ t = i+1

theorem edge_off {P : Knot} {o : V3} (gp : Generic P) (ap : Apart P o) {j : Nat}
    (hj : j < P.length) : det (vert P j) (vert P (j+1)) o ≠ 0 := by
  rw [det_roll o]
  apply ap _ _ (mark_vert gp j) (mark_vert gp (j+1))
  rintro ⟨s,t,h,e⟩
  have k := gp.arc j hj s t e
  omega

section
variable {P : Knot} {o : V3} {i a b t : Nat}

/-- The corner c as a point of edge i. -/
theorem tip_spot (S : Stage P o i a b t) : ∃ f g : Nat,
    ((f = 1 ∧ g = 0 ∧ t = i) ∨ (f = 0 ∧ g = 1 ∧ t = i+1)) ∧ vert P t = spot P i f g := by
  rcases S.tip with h | h
  · exact ⟨1,0,Or.inl ⟨rfl,rfl,h⟩,by rw [h]; exact (spot_low P i).symm⟩
  · exact ⟨0,1,Or.inr ⟨rfl,rfl,h⟩,by rw [h]; exact (spot_top P i).symm⟩

theorem det_spots (z u v : V3) (a b f g : Nat) : det z (mix a b u v) (mix f g u v) =
    ((a : Int)*(g : Int)-(b : Int)*(f : Int))*det u v z := by
  simp only [det,mix,plus,smul]
  grind

theorem line_spots (s t : Int) (u v : V3) (a b f g : Nat) :
    line s t (mix a b u v) (mix f g u v) =
      line (s*(a : Int)+t*(f : Int)) (s*(b : Int)+t*(g : Int)) u v := by
  simp only [line,mix,plus,smul,V3.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> grind

/-- The plane of b and c is that of edge i. -/
theorem plane (S : Stage P o i a b t) : ∃ k : Int, k ≠ 0 ∧ (t = i → k < 0) ∧
    (t = i+1 → 0 < k) ∧
    ∀ z, det z (spot P i a b) (vert P t) = k*det (vert P i) (vert P (i+1)) z := by
  obtain ⟨_,pa,pb,_⟩ := S.pl
  obtain ⟨f,g,h,e⟩ := tip_spot S
  have q : ∀ z, det z (spot P i a b) (vert P t) =
      ((a : Int)*(g : Int)-(b : Int)*(f : Int))*det (vert P i) (vert P (i+1)) z := by
    intro z
    rw [e]
    exact det_spots z _ _ a b f g
  rcases h with ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩
  · rw [h1,h2] at q
    refine ⟨_,?_,?_,?_,q⟩
    · omega
    · intro _
      omega
    · intro w
      omega
  · rw [h1,h2] at q
    refine ⟨_,?_,?_,?_,q⟩
    · omega
    · intro w
      omega
    · intro _
      omega

theorem base (S : Stage P o i a b t) : det o (spot P i a b) (vert P t) ≠ 0 :=
  S.fa _ (mark_vert S.gp t)

theorem det_self (p c : V3) : det c p c = 0 := det_back c p

/-- A mark off the plane of edge i is off all three circles. -/
theorem off_mark (S : Stage P o i a b t) {p : V3} (m : Mark P p)
    (h : det p (spot P i a b) (vert P t) ≠ 0) : Off o (spot P i a b) (vert P t) p := by
  refine ⟨h,?_,S.fa p m⟩
  apply S.ap p (vert P t) m (mark_vert S.gp t)
  rintro ⟨s,u,ne,e⟩
  have k := congrArg (fun v => det v (spot P i a b) (vert P t)) e
  have k : det (smul s p) (spot P i a b) (vert P t) =
      det (smul u (vert P t)) (spot P i a b) (vert P t) := k
  rw [det_scale,det_scale,det_back,Int.mul_zero] at k
  have s0 : s = 0 := (Int.mul_eq_zero.mp k).resolve_right h
  have u0 : u ≠ 0 := by
    intro z
    rcases ne with ne | ne
    · exact ne s0
    · exact ne z
  have q := det_scale'' o (spot P i a b) (vert P t) u
  rw [← e,s0] at q
  have z : det o (spot P i a b) (smul 0 p) = 0 := by
    rw [det_scale'',Int.zero_mul]
  rw [z] at q
  rcases Int.mul_eq_zero.mp q.symm with w | w
  · exact u0 w
  · exact base S w

theorem arc_point (P : Knot) (j x y s u : Nat) :
    mix s u (vert P j) (spot P j x y) = mix (s+u*x) (u*y) (vert P j) (vert P (j+1)) := by
  unfold spot
  simp only [mix,plus,smul,V3.mk.injEq,Int.natCast_add,Int.natCast_mul]
  refine ⟨?_,?_,?_⟩ <;> grind

theorem scale_point (P : Knot) (i m a b : Nat) :
    smul (m : Int) (spot P i a b) = mix (m*a) (m*b) (vert P i) (vert P (i+1)) := by
  unfold spot
  rw [smul_mix,mix_line,Int.natCast_mul,Int.natCast_mul]

theorem clear_b (S : Stage P o i a b t) {j x y : Nat} (hj : j < P.length) (ne : j ≠ i) :
    KT84.Arc.Clear (vert P j) (spot P j x y) (spot P i a b) := by
  intro m s u hm _ e
  rw [arc_point,scale_point] at e
  exact S.pl.2.2.2 m j _ _ hm hj ne e

/-- A hit of edges j and i at a corner of i is an adjacency. -/
theorem no_corner {j c e f g : Nat} (gp : Generic P) (hj : j < P.length) (hi : i < P.length)
    (ne : j ≠ i) (pos : 0 < c+e) (h : Hit P j i c e f g) (z : f = 0 ∨ g = 0) :
    ((j+1)%P.length = i ∧ c = 0 ∧ g = 0) ∨ ((i+1)%P.length = j ∧ e = 0 ∧ f = 0) := by
  rcases gp.meet j i c e f g hj hi ne pos h with k | k | k
  · exfalso
    obtain ⟨n1,n2,n3,n4⟩ := signs_nonzero ((crosses_sg P j i).mp k).2.2
    obtain ⟨_,_,p,q⟩ := positive n1 n2 n3 n4 pos h
    omega
  · exact Or.inl k
  · exact Or.inr k

theorem clear_c (S : Stage P o i a b t) {j x y : Nat} (hj : j < P.length) (ne : j ≠ i)
    (hy : 0 < y) (h0 : det (vert P j) (spot P i a b) (vert P t) ≠ 0)
    (hp : det (spot P j x y) (spot P i a b) (vert P t) ≠ 0) :
    KT84.Arc.Clear (vert P j) (spot P j x y) (vert P t) := by
  intro m s u hm pos e
  have k := congrArg (det (spot P i a b) (vert P t)) e
  rw [det_mix,det_scale'',det_last,Int.mul_zero,det_roll (vert P j),
    det_roll (spot P j x y)] at k
  have s0 : 0 < s := by
    apply Nat.pos_of_ne_zero
    intro z
    rw [z] at k
    have k : (u : Int)*det (spot P j x y) (spot P i a b) (vert P t) = 0 := by omega
    rcases Int.mul_eq_zero.mp k with w | w
    · omega
    · exact hp w
  have u0 : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro z
    rw [z] at k
    have k : (s : Int)*det (vert P j) (spot P i a b) (vert P t) = 0 := by omega
    rcases Int.mul_eq_zero.mp k with w | w
    · omega
    · exact h0 w
  obtain ⟨f,g,fg,eq⟩ := tip_spot S
  rw [arc_point,eq,scale_point] at e
  have hit : Hit P j i (s+u*x) (u*y) (m*f) (m*g) := Eq.symm e
  have p1 := Nat.mul_pos u0 hy
  rcases no_corner S.gp hj S.pl.1 ne (by omega) hit (by
    rcases fg with ⟨_,w,_⟩ | ⟨w,_⟩
    · right
      rw [w,Nat.mul_zero]
    · left
      rw [w,Nat.mul_zero]) with ⟨_,w,_⟩ | ⟨_,w,_⟩
  · omega
  · omega

/-! ## 4. Marks on the plane of edge i -/

theorem flat_point (S : Stage P o i a b t) {p : V3} (m : Mark P p)
    (h : det p (spot P i a b) (vert P t) = 0) :
    ∃ k s u : Int, 0 < k ∧ u ≠ 0 ∧ smul k p = line s u (spot P i a b) (vert P t) := by
  have D := base S
  have T := S.fa p m
  have c := cramer o (spot P i a b) (vert P t) p
  rw [h] at c
  have c' : smul (det o (spot P i a b) (vert P t)) p =
      line (det o p (vert P t)) (det o (spot P i a b) p) (spot P i a b) (vert P t) := by
    rw [c]
    simp only [three,line,plus,smul,V3.mk.injEq]
    refine ⟨?_,?_,?_⟩ <;> omega
  rcases Int.lt_or_gt_of_ne D with n | n
  · refine ⟨-det o (spot P i a b) (vert P t),-det o p (vert P t),-det o (spot P i a b) p,
      by omega,by omega,?_⟩
    have q : ∀ (k s u : Int) (p b c : V3), smul k p = line s u b c →
        smul (-k) p = line (-s) (-u) b c := by
      intro k s u p b c e
      simp only [line,plus,smul,V3.mk.injEq,Int.neg_mul] at e ⊢
      obtain ⟨e1,e2,e3⟩ := e
      refine ⟨?_,?_,?_⟩ <;> omega
    exact q _ _ _ _ _ _ c'
  · exact ⟨_,_,_,n,T,c'⟩

/-- A point of edge j with nonnegative coordinates on b c is a hit. -/
theorem flat_hit (S : Stage P o i a b t) {j x y : Nat} {k s u : Int} (hk : 0 < k) (hs : 0 ≤ s)
    (hu : 0 < u) (e : smul k (spot P j x y) = line s u (spot P i a b) (vert P t)) :
    ∃ c d f g : Nat, (0 < c ↔ 0 < x) ∧ (0 < d ↔ 0 < y) ∧ Hit P j i c d f g ∧
      (0 < s → 0 < f ∧ 0 < g) ∧ (s = 0 → (t = i ∧ g = 0) ∨ (t = i+1 ∧ f = 0)) := by
  obtain ⟨_,pa,pb,_⟩ := S.pl
  obtain ⟨f,g,fg,eq⟩ := tip_spot S
  rw [eq] at e
  unfold spot at e
  rw [smul_mix,line_spots] at e
  have nf : 0 ≤ s*(a : Int)+u*(f : Int) := by
    have q1 := Int.mul_nonneg hs (show (0 : Int) ≤ (a : Int) by omega)
    have q2 := Int.mul_nonneg (Int.le_of_lt hu) (show (0 : Int) ≤ (f : Int) by omega)
    omega
  have ng : 0 ≤ s*(b : Int)+u*(g : Int) := by
    have q1 := Int.mul_nonneg hs (show (0 : Int) ≤ (b : Int) by omega)
    have q2 := Int.mul_nonneg (Int.le_of_lt hu) (show (0 : Int) ≤ (g : Int) by omega)
    omega
  have ck : ((k.toNat : Nat) : Int) = k := Int.toNat_of_nonneg (Int.le_of_lt hk)
  have pk : 0 < k.toNat := by omega
  refine ⟨k.toNat*x,k.toNat*y,(s*(a : Int)+u*(f : Int)).toNat,
    (s*(b : Int)+u*(g : Int)).toNat,?_,?_,?_,?_,?_⟩
  · constructor
    · intro h
      apply Nat.pos_of_ne_zero
      intro z
      rw [z,Nat.mul_zero] at h
      omega
    · exact Nat.mul_pos pk
  · constructor
    · intro h
      apply Nat.pos_of_ne_zero
      intro z
      rw [z,Nat.mul_zero] at h
      omega
    · exact Nat.mul_pos pk
  · unfold Hit
    rw [mix_line,mix_line,Int.toNat_of_nonneg nf,Int.toNat_of_nonneg ng,Int.natCast_mul,
      Int.natCast_mul,ck]
    exact e
  · intro h
    have q1 := Int.mul_pos h (show (0 : Int) < (a : Int) by omega)
    have q2 := Int.mul_pos h (show (0 : Int) < (b : Int) by omega)
    have q3 := Int.mul_nonneg (Int.le_of_lt hu) (show (0 : Int) ≤ (f : Int) by omega)
    have q4 := Int.mul_nonneg (Int.le_of_lt hu) (show (0 : Int) ≤ (g : Int) by omega)
    constructor <;> omega
  · intro h
    rcases fg with ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩
    · left
      refine ⟨h3,?_⟩
      rw [h,h2]
      omega
    · right
      refine ⟨h3,?_⟩
      rw [h,h1]
      omega

/-- Inside b c: a crossing. -/
theorem flat_inside (S : Stage P o i a b t) {j x y : Nat} {k s u : Int} (hj : j < P.length)
    (ne : j ≠ i) (pos : 0 < x+y) (hk : 0 < k) (hs : 0 < s) (hu : 0 < u)
    (e : smul k (spot P j x y) = line s u (spot P i a b) (vert P t)) :
    Crosses P j i ∧ 0 < x ∧ 0 < y := by
  obtain ⟨c,d,f,g,h1,h2,h,h3,_⟩ := flat_hit S hk (Int.le_of_lt hs) hu e
  have q := h3 hs
  have pos' : 0 < c+d := by
    by_cases z : 0 < x
    · have := h1.mpr z
      omega
    · have := h2.mpr (by omega)
      omega
  rcases S.gp.meet j i c d f g hj S.pl.1 ne pos' h with w | ⟨_,_,w⟩ | ⟨_,_,w⟩
  · obtain ⟨n1,n2,n3,n4⟩ := signs_nonzero ((crosses_sg P j i).mp w).2.2
    obtain ⟨p1,p2,_,_⟩ := positive n1 n2 n3 n4 pos' h
    exact ⟨w,h1.mp p1,h2.mp p2⟩
  · omega
  · omega

theorem gp_zero (gp : Generic P) {j c d : Nat} (hj : j < P.length)
    (h : Hit P j i c d 0 0) : c = 0 ∧ d = 0 := by
  have e : smul (c : Int) (vert P j) = smul (-(d : Int)) (vert P (j+1)) := by
    unfold Hit at h
    simp only [mix,plus,smul,V3.mk.injEq] at h
    obtain ⟨e1,e2,e3⟩ := h
    simp only [smul,V3.mk.injEq,Int.neg_mul]
    refine ⟨?_,?_,?_⟩ <;> omega
  have k := gp.arc j hj _ _ e
  omega

/-- At c: the neighbour of i at that end. -/
theorem flat_corner (S : Stage P o i a b t) {j x y : Nat} {k u : Int} (hj : j < P.length)
    (ne : j ≠ i) (pos : 0 < x+y) (hk : 0 < k) (hu : 0 < u)
    (e : smul k (spot P j x y) = line 0 u (spot P i a b) (vert P t)) :
    (t = i ∧ (j+1)%P.length = i ∧ x = 0) ∨ (t = i+1 ∧ (i+1)%P.length = j ∧ y = 0) := by
  obtain ⟨c,d,f,g,h1,h2,h,_,h4⟩ := flat_hit S hk (Int.le_refl 0) hu e
  have pos' : 0 < c+d := by
    by_cases z : 0 < x
    · have := h1.mpr z
      omega
    · have := h2.mpr (by omega)
      omega
  have q := h4 rfl
  have pp : 0 < f+g := by
    apply Nat.pos_of_ne_zero
    intro z
    have f0 : f = 0 := by omega
    have g0 : g = 0 := by omega
    rw [f0,g0] at h
    have w := gp_zero S.gp hj h
    omega
  rcases no_corner S.gp hj S.pl.1 ne pos' h (by
    rcases q with ⟨_,w⟩ | ⟨_,w⟩
    · exact Or.inr w
    · exact Or.inl w) with ⟨w1,w2,w3⟩ | ⟨w1,w2,w3⟩
  · left
    refine ⟨?_,w1,?_⟩
    · rcases q with ⟨w,_⟩ | ⟨_,w⟩
      · exact w
      · omega
    · apply Classical.byContradiction
      intro z
      have := h1.mpr (by omega)
      omega
  · right
    refine ⟨?_,w1,?_⟩
    · rcases q with ⟨_,w⟩ | ⟨w,_⟩
      · omega
      · exact w
    · apply Classical.byContradiction
      intro z
      have := h2.mpr (by omega)
      omega

/-! ## 5. The value of turn at each point of edge j -/

theorem det_low (x y : Nat) (u v p q : V3) :
    det (mix x y u v) p q = (x : Int)*det u p q+(y : Int)*det v p q := by
  simp only [det,mix,plus,smul]
  grind

theorem det_mid (x y : Nat) (u v p q : V3) :
    det p (mix x y u v) q = (x : Int)*det p u q+(y : Int)*det p v q := by
  simp only [det,mix,plus,smul]
  grind

theorem low_spot (P : Knot) (j x y : Nat) (p q : V3) : det (spot P j x y) p q =
    (x : Int)*det (vert P j) p q+(y : Int)*det (vert P (j+1)) p q := det_low x y _ _ p q

theorem det_swap (p q r : V3) : det q p r = -det p q r := by
  simp only [det]
  grind

theorem one_smul' (v : V3) : smul 1 v = v := by
  cases v
  simp only [smul,Int.one_mul]

theorem alike_zero {x y : Int} (h : x = 0) : ¬Alike x y := by
  unfold Alike
  omega

theorem alike_scale {k : Int} (hk : 0 < k) (x y : Int) : Alike (k*x) y ↔ Alike x y := by
  have s := pos_scale hk x
  unfold Alike
  rw [s.1,s.2]

theorem cut_flat0 {x y p q : V3} (h : det x p q = 0) : ¬CutArc x y p q := by
  intro k
  unfold CutArc at k
  rw [det_roll x p q,h] at k
  omega

theorem cut_flat1 {x y p q : V3} (h : det y p q = 0) : ¬CutArc x y p q := by
  intro k
  unfold CutArc at k
  rw [det_roll y p q,h] at k
  omega

theorem cut_same {x y p q : V3} {k : Int} (hk : 0 < k) (e : det y p q = k*det x p q) :
    ¬CutArc x y p q := by
  have s := pos_scale hk (det x p q)
  intro h
  unfold CutArc at h
  rw [det_roll x p q,det_roll y p q,e] at h
  omega

/-- Both ends of edge i are on its plane. -/
theorem own_flat (S : Stage P o i a b t) :
    det (vert P i) (spot P i a b) (vert P t) = 0 ∧ det (vert P (i+1)) (spot P i a b) (vert P t) = 0 := by
  obtain ⟨k,_,_,_,q⟩ := plane S
  constructor
  · rw [q,det_back,Int.mul_zero]
  · rw [q,det_last,Int.mul_zero]

theorem tip_next {j : Nat} (z : t = i+1 ∧ (i+1)%P.length = j) : vert P j = vert P t := by
  rw [← z.2,vert_mod,z.1]

theorem tip_prev {j : Nat} (z : t = i ∧ (j+1)%P.length = i) : vert P (j+1) = vert P t := by
  have e : vert P ((j+1)%P.length) = vert P (j+1) := vert_mod P (j+1)
  rw [← e,z.2,z.1]

theorem start_wide (S : Stage P o i a b t) {j x y : Nat} (hj : j < P.length) (hy : 0 < y) :
    det (vert P j) (spot P j x y) o ≠ 0 := by
  have e : det (vert P j) (spot P j x y) o =
      (y : Int)*det (vert P j) (vert P (j+1)) o := det_on _ _ _ x y
  rw [e]
  exact Int.mul_ne_zero (by omega) (edge_off S.gp S.ap hj)

theorem turn_off (S : Stage P o i a b t) {j x y : Nat} (hj : j < P.length) (ne : j ≠ i)
    (hy : 0 < y) (M : Mark P (spot P j x y)) (h0 : det (vert P j) (spot P i a b) (vert P t) ≠ 0)
    (hp : det (spot P j x y) (spot P i a b) (vert P t) ≠ 0) :
    turn o (spot P i a b) (vert P t) (vert P j) (spot P j x y) =
      decide (CutArc (vert P j) (spot P j x y) (spot P i a b) (vert P t)) :=
  rule_off (base S) (off_mark S (mark_vert S.gp j) h0) (off_mark S M hp)
    (start_wide S hj hy) (clear_b S hj ne) (clear_c S hj ne hy h0 hp)

/-- Edge j meets the open arc b c: then it crosses edge i. -/
theorem cross_cut (S : Stage P o i a b t) {j : Nat} (hj : j < P.length) (ne : j ≠ i)
    (cut : CutArc (vert P j) (vert P (j+1)) (spot P i a b) (vert P t)) : ∃ c e f g : Nat,
    0 < c ∧ 0 < e ∧ 0 < f ∧ 0 < g ∧
      mix c e (vert P j) (vert P (j+1)) = mix f g (spot P i a b) (vert P t) ∧ Crosses P j i := by
  obtain ⟨c,e,f,g,hc,he,hf,hg,h⟩ := of_signs (a := vert P j) (b := vert P (j+1))
    (c := (spot P i a b)) (d := (vert P t)) cut
  refine ⟨c,e,f,g,hc,he,hf,hg,h,?_⟩
  have k : smul 1 (spot P j c e) = line (f : Int) (g : Int) (spot P i a b) (vert P t) := by
    rw [one_smul']
    exact h
  have pk : (0 : Int) < 1 := by decide
  have pf : (0 : Int) < (f : Int) := by omega
  have pg : (0 : Int) < (g : Int) := by omega
  exact (flat_inside S hj ne (show 0 < c+e by omega) pk pf pg k).1

/-- The plane of i meets the arc of j at one point only. -/
theorem flat_same {j x y c e f g : Nat} {p q : V3} (h0 : det (vert P j) p q ≠ 0)
    (h : mix c e (vert P j) (vert P (j+1)) = mix f g p q)
    (hp : det (spot P j x y) p q = 0) : smul (e : Int) (spot P j x y) =
      line ((y : Int)*(f : Int)) ((y : Int)*(g : Int)) p q := by
  rw [low_spot] at hp
  have z := congrArg (fun v => det v p q) h
  have z : det (mix c e (vert P j) (vert P (j+1))) p q = det (mix f g p q) p q := z
  rw [det_low,det_low,det_twice,det_back,Int.mul_zero,Int.mul_zero] at z
  have eq : ((e : Int)*(x : Int)-(y : Int)*(c : Int))*det (vert P j) p q =
      (e : Int)*((x : Int)*det (vert P j) p q+(y : Int)*det (vert P (j+1)) p q)-
      (y : Int)*((c : Int)*det (vert P j) p q+(e : Int)*det (vert P (j+1)) p q) := by
    grind
  rw [hp,z] at eq
  have eq : ((e : Int)*(x : Int)-(y : Int)*(c : Int))*det (vert P j) p q = 0 := by omega
  have k := (Int.mul_eq_zero.mp eq).resolve_right h0
  have k : (e : Int)*(x : Int) = (y : Int)*(c : Int) := by omega
  have r1 : smul (e : Int) (spot P j x y) =
      line ((e : Int)*(x : Int)) ((e : Int)*(y : Int)) (vert P j) (vert P (j+1)) :=
    smul_mix _ _ _ _ _
  have r2 : smul (y : Int) (mix c e (vert P j) (vert P (j+1))) =
      line ((y : Int)*(c : Int)) ((y : Int)*(e : Int)) (vert P j) (vert P (j+1)) :=
    smul_mix _ _ _ _ _
  rw [r1,k,Int.mul_comm (e : Int) (y : Int),← r2,h]
  exact smul_mix _ _ _ _ _

theorem flat_cut (S : Stage P o i a b t) {j x y : Nat} {k s u : Int} (hj : j < P.length)
    (ne : j ≠ i) (pos : 0 < x+y) (hk : 0 < k) (hs : 0 < s) (hu : 0 < u)
    (e : smul k (spot P j x y) = line s u (spot P i a b) (vert P t)) :
    CutArc (vert P j) (vert P (j+1)) (spot P i a b) (vert P t) := by
  obtain ⟨cr,hx,hy⟩ := flat_inside S hj ne pos hk hs hu e
  have r : line (k*(x : Int)) (k*(y : Int)) (vert P j) (vert P (j+1)) = line s u (spot P i a b) (vert P t) :=
    (smul_mix k x y _ _).symm.trans e
  have n := signs_nonzero ((crosses_sg P j i).mp cr).2.2
  have wide : det (vert P j) (vert P (j+1)) (vert P t) ≠ 0 := by
    rcases S.tip with h | h
    · rw [h]
      exact n.1
    · rw [h]
      exact n.2.1
  have p1 : 0 < k*(x : Int) := Int.mul_pos hk (by omega)
  have p2 : 0 < k*(y : Int) := Int.mul_pos hk (by omega)
  exact signs_of p1 p2 hs hu r wide

theorem turn_flat (S : Stage P o i a b t) {j x y : Nat} (hj : j < P.length) (ne : j ≠ i)
    (hx : 0 < x) (hy : 0 < y) (M : Mark P (spot P j x y)) (h0 : det (vert P j) (spot P i a b) (vert P t) ≠ 0)
    (hp : det (spot P j x y) (spot P i a b) (vert P t) = 0) :
    turn o (spot P i a b) (vert P t) (vert P j) (spot P j x y) =
      decide (CutArc (vert P j) (vert P (j+1)) (spot P i a b) (vert P t) ∧ Alike (det (vert P j) (spot P i a b) (vert P t)) (det o (spot P i a b) (vert P t))) := by
  have off := off_mark S (mark_vert S.gp j) h0
  have w : det (spot P j x y) (vert P j) o ≠ 0 := by
    have q := start_wide S (x := x) hj hy
    rw [det_swap (vert P j) (spot P j x y) o]
    omega
  rw [turn_symm]
  by_cases C : CutArc (vert P j) (vert P (j+1)) (spot P i a b) (vert P t)
  · obtain ⟨c,e,f,g,hc,he,hf,hg,h,_⟩ := cross_cut S hj ne C
    have q := flat_same h0 h hp
    have pe : (0 : Int) < (e : Int) := by omega
    have pf : (0 : Int) < (y : Int)*(f : Int) := Int.mul_pos (by omega) (by omega)
    have pg : (0 : Int) < (y : Int)*(g : Int) := Int.mul_pos (by omega) (by omega)
    have nf : (y : Int)*(f : Int) ≠ 0 := by omega
    have ng : (y : Int)*(g : Int) ≠ 0 := by omega
    rw [rule_side (base S) pe q (Or.inl ⟨nf,ng⟩) off w]
    exact decide_eq_decide.mpr ⟨fun z => ⟨C,z.2⟩,fun z => ⟨⟨pf,pg⟩,z.2⟩⟩
  · obtain ⟨k,s,u,hk,hu,e⟩ := flat_point S M hp
    have no : ¬(0 < s ∧ 0 < u) :=
      fun z => C (flat_cut S hj ne (show 0 < x+y by omega) hk z.1 z.2 e)
    have st : (s ≠ 0 ∧ u ≠ 0) ∨ (s = 0 ∧ u < 0) ∨ (u = 0 ∧ s < 0) := by
      by_cases z : s = 0
      · by_cases z' : 0 < u
        · exfalso
          rw [z] at e
          rcases flat_corner S hj ne (show 0 < x+y by omega) hk z' e with
            ⟨_,_,q⟩ | ⟨_,_,q⟩ <;> omega
        · exact Or.inr (Or.inl ⟨z,by omega⟩)
      · exact Or.inl ⟨z,hu⟩
    rw [rule_side (base S) hk e st off w]
    exact decide_eq_decide.mpr ⟨fun z => absurd z.1 no,fun z => absurd z.1 C⟩

/-- An end of j on the plane of i, not at the corner c. -/
theorem side_out (S : Stage P o i a b t) {j x y : Nat} {q : V3} (hj : j < P.length)
    (ne : j ≠ i) (pos : 0 < x+y) (tip : x = 0 ∨ y = 0) (M : Mark P (spot P j x y))
    (hp : det (spot P j x y) (spot P i a b) (vert P t) = 0)
    (no : ¬((t = i ∧ (j+1)%P.length = i ∧ x = 0) ∨ (t = i+1 ∧ (i+1)%P.length = j ∧ y = 0)))
    (off : Off o (spot P i a b) (vert P t) q) (w : det (spot P j x y) q o ≠ 0) :
    turn o (spot P i a b) (vert P t) (spot P j x y) q = false := by
  obtain ⟨k,s,u,hk,hu,e⟩ := flat_point S M hp
  have n1 : ¬(0 < s ∧ 0 < u) := by
    intro z
    obtain ⟨_,k1,k2⟩ := flat_inside S hj ne pos hk z.1 z.2 e
    omega
  have st : (s ≠ 0 ∧ u ≠ 0) ∨ (s = 0 ∧ u < 0) ∨ (u = 0 ∧ s < 0) := by
    by_cases z : s = 0
    · by_cases z' : 0 < u
      · exfalso
        rw [z] at e
        exact no (flat_corner S hj ne pos hk z' e)
      · exact Or.inr (Or.inl ⟨z,by omega⟩)
    · exact Or.inl ⟨z,hu⟩
  rw [rule_side (base S) hk e st off w]
  exact decide_eq_false (fun z => n1 z.1)

theorem turn_end (S : Stage P o i a b t) {j : Nat} (hj : j < P.length) (ne : j ≠ i)
    (h0 : det (vert P j) (spot P i a b) (vert P t) ≠ 0) (h1 : det (vert P (j+1)) (spot P i a b) (vert P t) = 0) :
    turn o (spot P i a b) (vert P t) (vert P j) (vert P (j+1)) =
      decide ((t = i ∧ (j+1)%P.length = i) ∧ Alike (det (vert P j) (spot P i a b) (vert P t)) (det o (spot P i a b) (vert P t)) ∧
        Alike (det o (vert P j) (vert P t)) (det o (spot P i a b) (vert P t))) := by
  have off := off_mark S (mark_vert S.gp j) h0
  rw [turn_symm]
  by_cases z : t = i ∧ (j+1)%P.length = i
  · rw [tip_prev z,rule_corner (base S) off]
    exact decide_eq_decide.mpr ⟨fun w => ⟨z,w⟩,fun w => w.2⟩
  · have e := spot_top P j
    have w : det (spot P j 0 1) (vert P j) o ≠ 0 := by
      have q := start_wide S (x := 0) (y := 1) hj (by omega)
      rw [det_swap (vert P j) (spot P j 0 1) o]
      omega
    have k := side_out S (x := 0) (y := 1) (q := vert P j) hj ne (by omega) (Or.inl rfl)
      (by rw [e]; exact mark_vert S.gp (j+1)) (by rw [e]; exact h1) (by
        rintro (⟨q1,q2,_⟩ | ⟨_,_,q⟩)
        · exact z ⟨q1,q2⟩
        · omega) off w
    rw [e] at k
    rw [k]
    exact Eq.symm (decide_eq_false (fun q => z q.1))

theorem turn_start (S : Stage P o i a b t) {j x y : Nat} (hj : j < P.length) (ne : j ≠ i)
    (hy : 0 < y) (M : Mark P (spot P j x y)) (h0 : det (vert P j) (spot P i a b) (vert P t) = 0)
    (hp : det (spot P j x y) (spot P i a b) (vert P t) ≠ 0) :
    turn o (spot P i a b) (vert P t) (vert P j) (spot P j x y) =
      decide ((t = i+1 ∧ (i+1)%P.length = j) ∧ Alike (det (spot P j x y) (spot P i a b) (vert P t)) (det o (spot P i a b) (vert P t)) ∧
        Alike (det o (spot P j x y) (vert P t)) (det o (spot P i a b) (vert P t))) := by
  have off := off_mark S M hp
  by_cases z : t = i+1 ∧ (i+1)%P.length = j
  · rw [tip_next z,rule_corner (base S) off]
    exact decide_eq_decide.mpr ⟨fun w => ⟨z,w⟩,fun w => w.2⟩
  · have e := spot_low P j
    have k := side_out S (x := 1) (y := 0) (q := spot P j x y) hj ne (by omega) (Or.inr rfl)
      (by rw [e]; exact mark_vert S.gp j) (by rw [e]; exact h0) (by
        rintro (⟨_,_,q⟩ | ⟨q1,q2,_⟩)
        · omega
        · exact z ⟨q1,q2⟩) off (by rw [e]; exact start_wide S hj hy)
    rw [e] at k
    rw [k]
    exact Eq.symm (decide_eq_false (fun q => z q.1))

end

/-! ## 6. What edge j leaves -/

noncomputable def cr (P : Knot) (j k : Nat) : Bool :=
  @decide (Crosses P j k) (Classical.propDecidable _)

theorem cr_yes {P : Knot} {j k : Nat} (h : Crosses P j k) : cr P j k = true :=
  @decide_eq_true _ (Classical.propDecidable _) h

theorem cr_no {P : Knot} {j k : Nat} (h : ¬Crosses P j k) : cr P j k = false :=
  @decide_eq_false _ (Classical.propDecidable _) h

/-- The wall of j before and after its crossing with k. -/
noncomputable def jump (P : Knot) (m : Coat) (j k : Nat) : Bool :=
  wall m (rank' P j k) != wall m (rank' P j k+1)

noncomputable def rest (P : Knot) (m : Coat) (o p q : V3) (j : Nat) : Bool :=
  (turn o p q (vert P j) (vert P (j+1)) && wall m (place P j 0 1)) !=
    par (List.range P.length) (fun k =>
      cr P j k && (jump P m j k && turn o p q (vert P j) (cp P j k)))

theorem par_three {α : Type} (l : List α) (f g h : α → Bool) :
    par l (fun a => (f a != g a) != h a) = ((par l f != par l g) != par l h) := by
  have e : par l (fun a => (f a != g a) != h a) =
      (par l (fun a => f a != g a) != par l h) := par_add l (fun a => f a != g a) h
  rw [e,par_add l f g]

theorem par_only (i : Nat) (g : Nat → Bool) (n : Nat) :
    par (List.range n) (fun k => decide (k = i) && g k) = (decide (i < n) && g i) := by
  induction n with
  | zero =>
    rw [decide_eq_false (Nat.not_lt_zero i)] <;> rfl
  | succ n ih =>
    have e := par_last n (fun k => decide (k = i) && g k)
    rw [e,ih]
    show ((decide (i < n) && g i) != (decide (n = i) && g n)) = (decide (i < n+1) && g i)
    by_cases h : n = i
    · rw [h,decide_eq_false (Nat.lt_irrefl i),decide_eq_true (rfl : i = i),
        decide_eq_true (show i < i+1 by omega)]
      generalize g i = v
      cases v <;> rfl
    · have k : decide (i < n+1) = decide (i < n) :=
        decide_eq_decide.mpr ⟨fun _ => by omega,fun _ => by omega⟩
      rw [k,decide_eq_false h]
      generalize decide (i < n) = u
      generalize g i = v
      cases u <;> cases v <;> rfl

theorem and3 : ∀ x y z : Bool, (x && (y && z)) = (z && (x && y)) := by
  decide

theorem and4 : ∀ x y b e a : Bool, (x && (y && ((true != b) != (e && !a)))) =
    (((x && y) != (x && (b && y))) != (e && (x && (y && !a)))) := by
  decide

theorem sum_a : ∀ e w0 w1 : Bool, ((e && w1) != (e && (w0 != w1))) =
    (false != ((e && w0) != false)) := by
  decide

theorem sum_b : ∀ e w : Bool, ((e && w) != false) = (false != (false != (e && w))) := by
  decide

theorem sum_c : ∀ w0 w1 r r1 a : Bool,
    ((true && w1) != (((w0 != w1) != (w0 != r)) != (true && (true && ((r != r1) && !a))))) =
      ((true && cond a r r1) != (false != false)) := by
  decide

section
variable {P : Knot} {d : Diagram} {T : List (Nat × Nat)} {N : Nat → Nat → Nat}

open Classical in
theorem walk_split (gp : Generic P) (l : Log P d T N) (f : Nat → Bool) (j c e : Nat) :
    (f (place P j 1 0) != f (place P j c e)) =
      par (List.range P.length) (fun k => cr P j k &&
        (decide (py P j k*c < e*px P j k) &&
          (f (rank' P j k) != f (rank' P j k+1)))) := by
  rw [walk gp l f j c e]
  apply par_congr
  intro k _
  by_cases h : Crosses P j k
  · rw [cr_yes h]
    by_cases q : py P j k*c < e*px P j k
    · rw [decide_eq_true (show Crosses P j k ∧ py P j k*c < e*px P j k from ⟨h,q⟩),
        decide_eq_true q] <;> rfl
    · rw [decide_eq_false (show ¬(Crosses P j k ∧ py P j k*c < e*px P j k) from
        fun z => q z.2),decide_eq_false q] <;> rfl
  · rw [cr_no h,decide_eq_false (show ¬(Crosses P j k ∧ py P j k*c < e*px P j k) from
      fun z => h z.1)] <;> rfl

theorem walk_all (gp : Generic P) (l : Log P d T N) (f : Nat → Bool) (j : Nat) :
    (f (place P j 1 0) != f (place P j 0 1)) =
      par (List.range P.length) (fun k => cr P j k &&
        (f (rank' P j k) != f (rank' P j k+1))) := by
  rw [walk_split gp l f j 0 1]
  apply par_congr
  intro k _
  by_cases h : Crosses P j k
  · have q := cross_pos h
    rw [decide_eq_true (show py P j k*0 < 1*px P j k by omega)] <;> rfl
  · rw [cr_no h] <;> rfl

variable {o : V3} {i a b t : Nat}

/-- Before, at or after the crossing with i, seen from the start of j. -/
theorem turn_cross (S : Stage P o i a b t) {j k : Nat} (hj : j < P.length) (ne : j ≠ i)
    (h0 : det (vert P j) (spot P i a b) (vert P t) ≠ 0) (C : CutArc (vert P j) (vert P (j+1)) (spot P i a b) (vert P t))
    (ci : Crosses P j i) (ck : Crosses P j k) :
    turn o (spot P i a b) (vert P t) (vert P j) (cp P j k) =
      ((true != decide (py P j k*px P j i < py P j i*px P j k)) !=
        (decide (k = i) && !decide (Alike (det (vert P j) (spot P i a b) (vert P t)) (det o (spot P i a b) (vert P t))))) := by
  have pi := cross_pos ci
  have zi : det (cp P j i) (spot P i a b) (vert P t) = 0 := by
    rw [cp_symm ci]
    have e : det (cp P i j) (spot P i a b) (vert P t) = _ := low_spot P i (px P i j) (py P i j) (spot P i a b) (vert P t)
    rw [e,(own_flat S).1,(own_flat S).2,Int.mul_zero,Int.mul_zero] <;> rfl
  by_cases z : k = i
  · rw [z]
    have v : turn o (spot P i a b) (vert P t) (vert P j) (cp P j i) = _ :=
      turn_flat S hj ne pi.1 pi.2 (mark_cross ci) h0 zi
    have u : decide (CutArc (vert P j) (vert P (j+1)) (spot P i a b) (vert P t) ∧
        Alike (det (vert P j) (spot P i a b) (vert P t)) (det o (spot P i a b) (vert P t))) = decide (Alike (det (vert P j) (spot P i a b) (vert P t)) (det o (spot P i a b) (vert P t))) :=
      decide_eq_decide.mpr ⟨fun q => q.2,fun q => ⟨C,q⟩⟩
    rw [v,u,decide_eq_false (Nat.lt_irrefl (py P j i*px P j i)),decide_eq_true (rfl : i = i)]
    generalize decide (Alike (det (vert P j) (spot P i a b) (vert P t)) (det o (spot P i a b) (vert P t))) = w
    cases w <;> rfl
  · have pk := cross_pos ck
    have li : det (cp P j i) (spot P i a b) (vert P t) = _ := low_spot P j (px P j i) (py P j i) (spot P i a b) (vert P t)
    have lk : det (cp P j k) (spot P i a b) (vert P t) = _ := low_spot P j (px P j k) (py P j k) (spot P i a b) (vert P t)
    rw [li] at zi
    have hp : det (cp P j k) (spot P i a b) (vert P t) ≠ 0 := by
      intro q
      rw [lk] at q
      have eq : ((px P j k : Int)*(py P j i : Int)-(px P j i : Int)*(py P j k : Int))*
          det (vert P j) (spot P i a b) (vert P t) =
          (py P j i : Int)*((px P j k : Int)*det (vert P j) (spot P i a b) (vert P t)+
            (py P j k : Int)*det (vert P (j+1)) (spot P i a b) (vert P t))-
          (py P j k : Int)*((px P j i : Int)*det (vert P j) (spot P i a b) (vert P t)+
            (py P j i : Int)*det (vert P (j+1)) (spot P i a b) (vert P t)) := by
        grind
      rw [q,zi,Int.mul_zero,Int.mul_zero] at eq
      have w := (Int.mul_eq_zero.mp (eq.trans (Int.sub_self 0))).resolve_right h0
      apply S.gp.double j k i (px P j k) (py P j k) (px P k j) (py P k j)
        (px P j i) (py P j i) (px P i j) (py P i j) ck ci z (by omega) (by omega)
        (cross_hit ck) (cross_hit ci)
      have c1 : ((px P j k*py P j i : Nat) : Int) = (px P j k : Int)*(py P j i : Int) :=
        Int.natCast_mul _ _
      have c2 : ((px P j i*py P j k : Nat) : Int) = (px P j i : Int)*(py P j k : Int) :=
        Int.natCast_mul _ _
      omega
    have v : turn o (spot P i a b) (vert P t) (vert P j) (cp P j k) = _ :=
      turn_off S hj ne pk.2 (mark_cross ck) h0 hp
    have mid : CutArc (vert P j) (cp P j k) (spot P i a b) (vert P t) ↔ _ :=
      cut_mid (a := vert P j) (b := vert P (j+1)) (o := (spot P i a b)) (q := (vert P t)) (x := px P j k) pk.2
    have hp' := hp
    rw [lk] at hp'
    have bef := before_cut pi.1 pi.2 h0 zi hp'
    have mid : CutArc (vert P j) (cp P j k) (spot P i a b) (vert P t) ↔
        CutArc (vert P j) (vert P (j+1)) (spot P i a b) (vert P t) ∧
          Opp (det (spot P i a b) (vert P t) (vert P j)) (det (spot P i a b) (vert P t) (cp P j k)) := mid
    rw [det_roll (vert P j),det_roll (cp P j k),lk] at mid
    have v : turn o (spot P i a b) (vert P t) (vert P j) (cp P j k) =
      decide (CutArc (vert P j) (cp P j k) (spot P i a b) (vert P t)) := v
    rw [v,decide_eq_false z]
    by_cases q : Opp (det (vert P j) (spot P i a b) (vert P t)) ((px P j k : Int)*det (vert P j) (spot P i a b) (vert P t)+
        (py P j k : Int)*det (vert P (j+1)) (spot P i a b) (vert P t))
    · have n : ¬py P j k*px P j i < py P j i*px P j k := fun w => (bef.mp w) q
      rw [decide_eq_true (mid.mpr ⟨C,q⟩),decide_eq_false n] <;> rfl
    · have n : ¬CutArc (vert P j) (cp P j k) (spot P i a b) (vert P t) :=
        fun w => q (mid.mp w).2
      rw [decide_eq_false n,decide_eq_true (bef.mpr q)] <;> rfl

theorem rest_value (S : Stage P o i a b t) (l : Log P d T N) (m : Coat) {j : Nat}
    (hj : j < P.length) : rest P m o (spot P i a b) (vert P t) j =
      ((decide (CutArc (vert P j) (vert P (j+1)) (spot P i a b) (vert P t)) &&
          cond (decide (Alike (det (vert P j) (spot P i a b) (vert P t)) (det o (spot P i a b) (vert P t))))
            (wall m (rank' P j i)) (wall m (rank' P j i+1))) !=
        ((decide ((t = i+1 ∧ (i+1)%P.length = j) ∧
            Alike (det (vert P (j+1)) (spot P i a b) (vert P t)) (det o (spot P i a b) (vert P t)) ∧ Alike (det o (vert P (j+1)) (vert P t)) (det o (spot P i a b) (vert P t))) &&
            wall m (place P j 1 0)) !=
          (decide ((t = i ∧ (j+1)%P.length = i) ∧
            Alike (det (vert P j) (spot P i a b) (vert P t)) (det o (spot P i a b) (vert P t)) ∧ Alike (det o (vert P j) (vert P t)) (det o (spot P i a b) (vert P t))) &&
            wall m (place P j 0 1)))) := by
  have gp := S.gp
  have own := own_flat S
  have low := fun x y => low_spot P j x y (spot P i a b) (vert P t)
  have mark1 : Mark P (spot P j 0 1) := by
    rw [spot_top]
    exact mark_vert gp (j+1)
  unfold rest
  by_cases u0 : det (vert P j) (spot P i a b) (vert P t) = 0
  · have c0 : ¬CutArc (vert P j) (vert P (j+1)) (spot P i a b) (vert P t) := cut_flat0 u0
    have p0 : ¬((t = i ∧ (j+1)%P.length = i) ∧
        Alike (det (vert P j) (spot P i a b) (vert P t)) (det o (spot P i a b) (vert P t)) ∧ Alike (det o (vert P j) (vert P t)) (det o (spot P i a b) (vert P t))) :=
      fun z => alike_zero u0 z.2.1
    rw [decide_eq_false c0,decide_eq_false p0]
    by_cases u1 : det (vert P (j+1)) (spot P i a b) (vert P t) = 0
    · have n0 : ¬((t = i+1 ∧ (i+1)%P.length = j) ∧
          Alike (det (vert P (j+1)) (spot P i a b) (vert P t)) (det o (spot P i a b) (vert P t)) ∧ Alike (det o (vert P (j+1)) (vert P t)) (det o (spot P i a b) (vert P t))) :=
        fun z => alike_zero u1 z.2.1
      have t1 : turn o (spot P i a b) (vert P t) (vert P j) (vert P (j+1)) = false := rule_flat (base S) u0 u1
      have pz : par (List.range P.length) (fun k => cr P j k &&
          (jump P m j k && turn o (spot P i a b) (vert P t) (vert P j) (cp P j k))) = false := by
        apply par_zero
        intro k _
        have e : det (cp P j k) (spot P i a b) (vert P t) = 0 := by
          have w : det (cp P j k) (spot P i a b) (vert P t) = _ := low (px P j k) (py P j k)
          rw [w,u0,u1,Int.mul_zero,Int.mul_zero] <;> rfl
        rw [rule_flat (base S) u0 e,Bool.and_false,Bool.and_false]
      rw [decide_eq_false n0,t1,pz] <;> rfl
    · have ne : j ≠ i := by
        intro z
        apply u1
        rw [z]
        exact own.2
      obtain ⟨E,hE⟩ : ∃ E : Bool, E = decide ((t = i+1 ∧ (i+1)%P.length = j) ∧
          Alike (det (vert P (j+1)) (spot P i a b) (vert P t)) (det o (spot P i a b) (vert P t)) ∧ Alike (det o (vert P (j+1)) (vert P t)) (det o (spot P i a b) (vert P t))) :=
        ⟨_,rfl⟩
      have values : ∀ x y : Nat, 0 < y → Mark P (spot P j x y) →
          turn o (spot P i a b) (vert P t) (vert P j) (spot P j x y) = E := by
        intro x y hy M
        have py' : (0 : Int) < (y : Int) := by omega
        have a1 : det (spot P j x y) (spot P i a b) (vert P t) = (y : Int)*det (vert P (j+1)) (spot P i a b) (vert P t) := by
          rw [low x y,u0,Int.mul_zero,Int.zero_add]
        have hp : det (spot P j x y) (spot P i a b) (vert P t) ≠ 0 := by
          rw [a1]
          exact Int.mul_ne_zero (by omega) u1
        rw [turn_start S hj ne hy M u0 hp,hE]
        apply decide_eq_decide.mpr
        apply and_congr_right
        intro z
        have a2 : det o (spot P j x y) (vert P t) = (y : Int)*det o (vert P (j+1)) (vert P t) := by
          have w : det o (spot P j x y) (vert P t) = (x : Int)*det o (vert P j) (vert P t)+
            (y : Int)*det o (vert P (j+1)) (vert P t) := det_mid x y _ _ _ _
          have w0 : det o (vert P j) (vert P t) = 0 := by
            rw [tip_next z]
            exact det_last _ _
          rw [w,w0,Int.mul_zero,Int.zero_add]
        rw [a1,a2,alike_scale py' (det (vert P (j+1)) (spot P i a b) (vert P t)),
          alike_scale py' (det o (vert P (j+1)) (vert P t))]
      have t1 := values 0 1 (by omega) mark1
      rw [spot_top] at t1
      have pz : par (List.range P.length) (fun k => cr P j k &&
          (jump P m j k && turn o (spot P i a b) (vert P t) (vert P j) (cp P j k))) =
          (E && (wall m (place P j 1 0) != wall m (place P j 0 1))) := by
        rw [walk_all gp l (wall m) j,← par_and]
        apply par_congr
        intro k _
        by_cases h : Crosses P j k
        · have v : turn o (spot P i a b) (vert P t) (vert P j) (cp P j k) = E :=
            values _ _ (cross_pos h).2 (mark_cross h)
          rw [v]
          exact and3 _ _ _
        · rw [cr_no h]
          exact (Bool.and_false _).symm
      rw [← hE,t1,pz]
      exact sum_a _ _ _
  · have ne : j ≠ i := by
      intro z
      apply u0
      rw [z]
      exact own.1
    by_cases u1 : det (vert P (j+1)) (spot P i a b) (vert P t) = 0
    · have c0 : ¬CutArc (vert P j) (vert P (j+1)) (spot P i a b) (vert P t) := cut_flat1 u1
      have n0 : ¬((t = i+1 ∧ (i+1)%P.length = j) ∧
          Alike (det (vert P (j+1)) (spot P i a b) (vert P t)) (det o (spot P i a b) (vert P t)) ∧ Alike (det o (vert P (j+1)) (vert P t)) (det o (spot P i a b) (vert P t))) :=
        fun z => alike_zero u1 z.2.1
      have pz : par (List.range P.length) (fun k => cr P j k &&
          (jump P m j k && turn o (spot P i a b) (vert P t) (vert P j) (cp P j k))) = false := by
        apply par_zero
        intro k _
        by_cases h : Crosses P j k
        · have pk := cross_pos h
          have pk' : (0 : Int) < (px P j k : Int) := by omega
          have e : det (cp P j k) (spot P i a b) (vert P t) = (px P j k : Int)*det (vert P j) (spot P i a b) (vert P t) := by
            have w : det (cp P j k) (spot P i a b) (vert P t) = _ := low (px P j k) (py P j k)
            rw [w,u1,Int.mul_zero,Int.add_zero]
          have hp : det (cp P j k) (spot P i a b) (vert P t) ≠ 0 := by
            rw [e]
            exact Int.mul_ne_zero (by omega) u0
          have v : turn o (spot P i a b) (vert P t) (vert P j) (cp P j k) =
              decide (CutArc (vert P j) (cp P j k) (spot P i a b) (vert P t)) :=
            turn_off S hj ne pk.2 (mark_cross h) u0 hp
          rw [v,decide_eq_false (cut_same pk' e),Bool.and_false,Bool.and_false]
        · rw [cr_no h] <;> rfl
      rw [decide_eq_false c0,decide_eq_false n0,turn_end S hj ne u0 u1,pz]
      exact sum_b _ _
    · have n0 : ¬((t = i+1 ∧ (i+1)%P.length = j) ∧
          Alike (det (vert P (j+1)) (spot P i a b) (vert P t)) (det o (spot P i a b) (vert P t)) ∧ Alike (det o (vert P (j+1)) (vert P t)) (det o (spot P i a b) (vert P t))) := by
        intro z
        apply u0
        rw [tip_next z.1]
        exact det_back _ _
      have p0 : ¬((t = i ∧ (j+1)%P.length = i) ∧
          Alike (det (vert P j) (spot P i a b) (vert P t)) (det o (spot P i a b) (vert P t)) ∧ Alike (det o (vert P j) (vert P t)) (det o (spot P i a b) (vert P t))) := by
        intro z
        apply u1
        rw [tip_prev z.1]
        exact det_back _ _
      have hp1 : det (spot P j 0 1) (spot P i a b) (vert P t) ≠ 0 := by
        rw [spot_top]
        exact u1
      have t1 := turn_off S hj ne (show (0 : Nat) < 1 by omega) mark1 u0 hp1
      rw [spot_top] at t1
      rw [decide_eq_false n0,decide_eq_false p0,t1]
      by_cases C : CutArc (vert P j) (vert P (j+1)) (spot P i a b) (vert P t)
      · obtain ⟨_,_,_,_,_,_,_,_,_,ci⟩ := cross_cut S hj ne C
        have pz := (par_congr (List.range P.length)
          (f := fun k => cr P j k &&
            (jump P m j k && turn o (spot P i a b) (vert P t) (vert P j) (cp P j k)))
          (g := fun k => ((cr P j k && jump P m j k) !=
            (cr P j k && (decide (py P j k*px P j i < py P j i*px P j k) && jump P m j k))) !=
            (decide (k = i) && (cr P j k && (jump P m j k &&
              !decide (Alike (det (vert P j) (spot P i a b) (vert P t)) (det o (spot P i a b) (vert P t))))))) (by
            intro k _
            by_cases h : Crosses P j k
            · show (cr P j k && (jump P m j k && turn o (spot P i a b) (vert P t) (vert P j) (cp P j k))) = _
              rw [turn_cross S hj ne u0 C ci h]
              exact and4 _ _ _ _ _
            · show (cr P j k && (jump P m j k && turn o (spot P i a b) (vert P t) (vert P j) (cp P j k))) =
                (((cr P j k && jump P m j k) != (cr P j k &&
                  (decide (py P j k*px P j i < py P j i*px P j k) && jump P m j k))) !=
                  (decide (k = i) && (cr P j k && (jump P m j k &&
                    !decide (Alike (det (vert P j) (spot P i a b) (vert P t)) (det o (spot P i a b) (vert P t)))))))
              rw [cr_no h]
              show false = ((false != false) != (decide (k = i) && false))
              rw [Bool.and_false] <;> rfl)).trans
          (par_three (List.range P.length) (fun k => cr P j k && jump P m j k)
            (fun k => cr P j k &&
              (decide (py P j k*px P j i < py P j i*px P j k) && jump P m j k))
            (fun k => decide (k = i) && (cr P j k && (jump P m j k &&
              !decide (Alike (det (vert P j) (spot P i a b) (vert P t)) (det o (spot P i a b) (vert P t)))))))
        have f1 : par (List.range P.length) (fun k => cr P j k && jump P m j k) =
            (wall m (place P j 1 0) != wall m (place P j 0 1)) := (walk_all gp l (wall m) j).symm
        have f2 : par (List.range P.length) (fun k => cr P j k &&
            (decide (py P j k*px P j i < py P j i*px P j k) && jump P m j k)) =
            (wall m (place P j 1 0) != wall m (rank' P j i)) :=
          (walk_split gp l (wall m) j (px P j i) (py P j i)).symm
        have f3 := par_only i (fun k => cr P j k && (jump P m j k &&
          !decide (Alike (det (vert P j) (spot P i a b) (vert P t)) (det o (spot P i a b) (vert P t))))) P.length
        have f3 : par (List.range P.length) (fun k => decide (k = i) && (cr P j k &&
            (jump P m j k && !decide (Alike (det (vert P j) (spot P i a b) (vert P t)) (det o (spot P i a b) (vert P t)))))) =
            (decide (i < P.length) && (cr P j i && (jump P m j i &&
              !decide (Alike (det (vert P j) (spot P i a b) (vert P t)) (det o (spot P i a b) (vert P t)))))) := f3
        rw [decide_eq_true S.pl.1,cr_yes ci] at f3
        rw [pz,f1,f2,f3,decide_eq_true C]
        exact sum_c _ _ _ _ _
      · have pz : par (List.range P.length) (fun k => cr P j k &&
            (jump P m j k && turn o (spot P i a b) (vert P t) (vert P j) (cp P j k))) = false := by
          apply par_zero
          intro k _
          by_cases h : Crosses P j k
          · have pk := cross_pos h
            have v : turn o (spot P i a b) (vert P t) (vert P j) (cp P j k) = false := by
              by_cases hp : det (cp P j k) (spot P i a b) (vert P t) = 0
              · have v : turn o (spot P i a b) (vert P t) (vert P j) (cp P j k) =
                    decide (CutArc (vert P j) (vert P (j+1)) (spot P i a b) (vert P t) ∧
                      Alike (det (vert P j) (spot P i a b) (vert P t)) (det o (spot P i a b) (vert P t))) :=
                  turn_flat S hj ne pk.1 pk.2 (mark_cross h) u0 hp
                rw [v]
                exact decide_eq_false (fun z => C z.1)
              · have v : turn o (spot P i a b) (vert P t) (vert P j) (cp P j k) =
                    decide (CutArc (vert P j) (cp P j k) (spot P i a b) (vert P t)) :=
                  turn_off S hj ne pk.2 (mark_cross h) u0 hp
                rw [v]
                exact decide_eq_false (fun z =>
                  C ((cut_mid (x := px P j k) (b := vert P (j+1)) pk.2).mp z).1)
            rw [v,Bool.and_false,Bool.and_false]
          · rw [cr_no h] <;> rfl
        rw [pz,decide_eq_false C] <;> rfl

end

#print axioms rule_side
#print axioms turn_cross
#print axioms rest_value
end KT84.Ray
