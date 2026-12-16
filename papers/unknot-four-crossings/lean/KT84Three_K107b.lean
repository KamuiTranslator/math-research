import KT84Trade_K106b
import KT84Plane_K75b

/- KT03 R26 K107b. Move III on the sphere. Edge i of P from a to b is replaced
   by a c and c b. The strands e and f cross inside the triangle, and no
   other edge touches it. Then exactly three pairs of neighbouring visits
   change their order, and the three edges turn round one face. -/
namespace KT84.Actual
open H7.Raw H7.Raw.Local KT84.Surface
set_option maxHeartbeats 4000000

/-! ## 1. Order along an edge, by the side of a third plane -/

theorem early_param {P : Knot} {i j k a b c d e f g h : Nat} (cj : Crosses P i j)
    (ck : Crosses P i k) (p : 0 < a+b) (q : 0 < e+f) (hj : Hit P i j a b c d)
    (hk : Hit P i k e f g h) : Earlier P i j k ↔ b*e < f*a := by
  have nj := Int.natAbs_pos.mpr (signs_nonzero ((crosses_sg P i j).mp cj).2.2).2.2.2
  have nk := Int.natAbs_pos.mpr (signs_nonzero ((crosses_sg P i k).mp ck).2.2).2.2.2
  obtain ⟨pa,_,x⟩ := balance cj p hj
  obtain ⟨pe,_,y⟩ := balance ck q hk
  exact (early_iff cj ck).trans (compare pa pe nj nk x y).symm

theorem sign_three {B w x v : Int} (hx : 0 < x) (hB : B ≠ 0) (hw : w ≠ 0)
    (e : B*w = x*v) : v ≠ 0 ∧ (0 < w ↔ (0 < B ↔ 0 < v)) := by
  rcases Int.lt_trichotomy B 0 with h | h | h
  · have e' : (-B)*w = x*(-v) := by
      rw [Int.neg_mul,Int.mul_neg,e]
    obtain ⟨s1,s2⟩ := same_sign (show 0 < -B by omega) hx e'
    have nv : v ≠ 0 := by
      intro z
      exact hw (s2.mpr (by omega))
    refine ⟨nv,?_⟩
    rw [s1]
    constructor
    · intro k
      exact ⟨fun z => absurd z (by omega),fun z => absurd z (by omega)⟩
    · intro k
      have m : ¬0 < v := fun z => absurd (k.mpr z) (by omega)
      omega
  · exact absurd h hB
  · obtain ⟨s1,s2⟩ := same_sign h hx e
    have nv : v ≠ 0 := fun z => hw (s2.mpr z)
    refine ⟨nv,?_⟩
    rw [s1]
    exact ⟨fun k => ⟨fun _ => k,fun _ => h⟩,fun k => k.mp h⟩

/-- On edge e the crossing with m comes before the crossing with k, if and
    only if that second point lies on the side of m to which e leads. -/
theorem early_side {P : Knot} {e m k z1 z2 u v : Nat} (g : Generic P)
    (cm : Crosses P e m) (ck : Crosses P e k) (ne : m ≠ k) (pos : 0 < z1+z2)
    (hz : Hit P e k z1 z2 u v) :
    (z1 : Int)*d1 P m e+(z2 : Int)*d2 P m e ≠ 0 ∧
    (Earlier P e m k ↔ (0 < d2 P m e ↔ 0 < (z1 : Int)*d1 P m e+(z2 : Int)*d2 P m e)) := by
  obtain ⟨_,_,⟨x,y,u',v',px,py,_,_,hx⟩,_⟩ := id cm
  have r := (relations hx).2.1
  have n := (signs_nonzero ((crosses_sg P e m).mp cm).2.2).2.2.2
  have far := g.double e m k x y u' v' z1 z2 u v cm ck ne (by omega) pos hx hz
  have c1 : ((y*z1 : Nat) : Int) = (y : Int)*(z1 : Int) := Int.natCast_mul _ _
  have c2 : ((z2*x : Nat) : Int) = (z2 : Int)*(x : Int) := Int.natCast_mul _ _
  have c3 := Nat.mul_comm x z2
  have c4 := Nat.mul_comm z1 y
  have r' : (x : Int)*d1 P m e = -((y : Int)*d2 P m e) := by omega
  have eq : d2 P m e*((z2 : Int)*(x : Int)-(y : Int)*(z1 : Int)) =
      (x : Int)*((z1 : Int)*d1 P m e+(z2 : Int)*d2 P m e) := by
    have s : (x : Int)*((z1 : Int)*d1 P m e+(z2 : Int)*d2 P m e) =
        (z1 : Int)*((x : Int)*d1 P m e)+(z2 : Int)*(x : Int)*d2 P m e := by grind
    rw [s,r']
    grind
  have nw : (z2 : Int)*(x : Int)-(y : Int)*(z1 : Int) ≠ 0 := by
    intro z
    apply far
    rw [c3,c4]
    omega
  obtain ⟨nv,s⟩ := sign_three (show (0 : Int) < (x : Int) by omega) n nw eq
  refine ⟨nv,?_⟩
  rw [early_param cm ck (by omega) pos hx hz,← s]
  constructor <;> intro h <;> omega

theorem early_turn {P : Knot} {i j k : Nat} (g : Generic P) (cj : Crosses P i j)
    (ck : Crosses P i k) (ne : j ≠ k) : Earlier P i k j ↔ ¬Earlier P i j k := by
  constructor
  · intro h
    exact early_asym ck cj h
  · intro h
    rcases before_total g (s := (i,j)) (t := (i,k)) cj ck
        (fun z => ne (congrArg Prod.snd z)) with b | b
    · rcases after_at b with x | ⟨_,x⟩
      · exact absurd x (Nat.lt_irrefl i)
      · exact absurd x h
    · rcases after_at b with x | ⟨_,x⟩
      · exact absurd x (Nat.lt_irrefl i)
      · exact x

theorem side_turn {P : Knot} {i j : Nat} (c : Crosses P i j) :
    0 < d2 P j i ↔ ¬0 < d2 P i j := by
  rcases ((crosses_pat P i j).mp c).2.2 with ⟨p1,p2,p3,p4⟩ | ⟨p1,p2,p3,p4⟩
  · constructor <;> intro h <;> omega
  · constructor <;> intro h <;> omega

/-- The plane of e at one common point of a and k. -/
theorem seen {P : Knot} {e a k y1 y2 w1 w2 : Nat} (h : Hit P a k y1 y2 w1 w2) :
    (y1 : Int)*d1 P e a+(y2 : Int)*d2 P e a = (w1 : Int)*d1 P e k+(w2 : Int)*d2 P e k := by
  have z := congrArg (det (vert P e) (vert P (e+1))) h
  rw [mix_line,mix_line,det_line,det_line] at z
  exact z

theorem knit {s1 s3 x1 x3 q : Prop} (a : s1 ↔ (¬x1 ↔ q)) (b : ¬s3 ↔ (x3 ↔ q)) :
    s1 ↔ (x1 ↔ (x3 ↔ s3)) := by
  have k : s3 ↔ ¬(x3 ↔ q) :=
    ⟨fun h z => b.mpr z h,fun h => Classical.byContradiction (fun n => h (b.mp n))⟩
  rw [a,k]
  by_cases p3 : x1 <;> by_cases p4 : x3 <;> by_cases p5 : q <;> simp [p3,p4,p5]

theorem knot_two {a b c : Prop} (t : a ↔ (b ↔ c)) : ¬(a ↔ (b ↔ ¬c)) := by
  rw [t]
  by_cases p : b <;> by_cases q : c <;> simp [p,q]

theorem knot_three {a b c s : Prop} (x : a ↔ s) (y : ¬c ↔ (b ↔ s))
    (z : ¬¬c ↔ (b ↔ a)) : False := by
  rw [x,← y] at z
  by_cases p : c
  · exact (z.mp (fun n => n p)) p
  · exact (z.mpr p) p

/-- Three edges that cross in pairs: two orders and the signs give the third. -/
theorem third_order {P : Knot} {i e f : Nat} (g : Generic P) (xe : Crosses P i e)
    (xf : Crosses P i f) (xx : Crosses P e f) (ne : e ≠ f) (ni : e ≠ i) :
    Earlier P i e f ↔ (0 < d2 P i e ↔ (0 < d2 P e f ↔ Earlier P f i e)) := by
  obtain ⟨_,_,⟨y1,y2,w1,w2,p1,p2,p3,p4,h⟩,_⟩ := id xf
  have h' : Hit P f i w1 w2 y1 y2 := Eq.symm h
  have a := (early_side g xe xf ne (by omega) h).2
  have b := (early_side g (crosses_symm xx) (crosses_symm xf) ni (by omega) h').2
  rw [early_turn g (crosses_symm xf) (crosses_symm xx) (Ne.symm ni)] at b
  rw [side_turn xe] at a
  rw [← seen h] at b
  exact knit a b

/-! ## 2. Values at a, c and b -/

theorem det_tri (p q a c b : V3) (r s t : Nat) : det p q (tri r s t a c b) =
    (r : Int)*det p q a+(s : Int)*det p q c+(t : Int)*det p q b := by
  simp only [det,tri,mix,plus,smul]
  grind

theorem det_wheel (a c b : V3) : det c b a = det a c b := by
  simp only [det]
  grind

theorem det_odd (a c b : V3) : det a b c = -det a c b := by
  simp only [det]
  grind

theorem bent_d {P Q : Knot} {i j : Nat} {c : V3} (b : Bend P Q i c) (hj : j < P.length)
    (nj : j ≠ i) : d1 Q (moved i j) i = d1 P j i ∧
      d2 Q (moved i j) i = det (vert P j) (vert P (j+1)) c ∧
      d1 Q (moved i j) (i+1) = det (vert P j) (vert P (j+1)) c ∧
      d2 Q (moved i j) (i+1) = d2 P j i := by
  obtain ⟨a1,a2⟩ := edge_moved b hj nj
  unfold d1 d2
  rw [a1,a2,bend_low b (Nat.le_refl i),bend_mid b,
    bend_high b (show i < i+1 by omega) b.site]
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- The strand j crosses the new edge with the sign of the old one. -/
theorem bent_pat {P Q : Knot} {i j k : Nat} {c : V3} (b : Bend P Q i c)
    (nj : j ≠ i) (cp : Crosses P i j) (hk : k = i ∨ k = i+1)
    (cq : Crosses Q k (moved i j)) :
    (Pat P i j → Pat Q k (moved i j)) ∧ (Pat P j i → Pat Q (moved i j) k) := by
  obtain ⟨v1,v2,v3,v4⟩ := bent_d b cp.2.1 nj
  have q := ((crosses_pat Q k (moved i j)).mp cq).2.2
  rcases hk with h | h
  · rw [h] at q ⊢
    constructor
    · rintro ⟨p1,p2,p3,p4⟩
      rcases q with q | ⟨q1,q2,q3,q4⟩
      · exact q
      · exfalso
        omega
    · rintro ⟨p1,p2,p3,p4⟩
      rcases q with ⟨q1,q2,q3,q4⟩ | q
      · exfalso
        omega
      · exact q
  · rw [h] at q ⊢
    constructor
    · rintro ⟨p1,p2,p3,p4⟩
      rcases q with q | ⟨q1,q2,q3,q4⟩
      · exact q
      · exfalso
        omega
    · rintro ⟨p1,p2,p3,p4⟩
      rcases q with ⟨q1,q2,q3,q4⟩ | q
      · exfalso
        omega
      · exact q

theorem bent_hand {P Q : Knot} {i j k : Nat} {c : V3} (b : Bend P Q i c)
    (nj : j ≠ i) (cp : Crosses P i j) (hk : k = i ∨ k = i+1)
    (cq : Crosses Q k (moved i j)) :
    (0 < d2 Q k (moved i j) ↔ 0 < d2 P i j) ∧ (0 < d2 Q (moved i j) k ↔ 0 < d2 P j i) := by
  obtain ⟨u,v⟩ := bent_pat b nj cp hk cq
  rcases ((crosses_pat P i j).mp cp).2.2 with p | p
  · obtain ⟨q1,q2,q3,q4⟩ := u p
    obtain ⟨p1,p2,p3,p4⟩ := p
    constructor <;> constructor <;> intro h <;> omega
  · obtain ⟨q1,q2,q3,q4⟩ := v p
    obtain ⟨p1,p2,p3,p4⟩ := p
    constructor <;> constructor <;> intro h <;> omega

/-- A strand that crosses a b meets only one of a c and c b. -/
theorem one_side {P Q : Knot} {i j : Nat} {c : V3} (b : Bend P Q i c) (nj : j ≠ i)
    (cp : Crosses P i j) (cl : Crosses Q i (moved i j))
    (cr : Crosses Q (i+1) (moved i j)) : False := by
  obtain ⟨v1,v2,v3,v4⟩ := bent_d b cp.2.1 nj
  have p := ((crosses_pat P i j).mp cp).2.2
  have q := ((crosses_pat Q i (moved i j)).mp cl).2.2
  have r := ((crosses_pat Q (i+1) (moved i j)).mp cr).2.2
  rcases p with ⟨p1,p2,p3,p4⟩ | ⟨p1,p2,p3,p4⟩ <;>
    rcases q with ⟨q1,q2,q3,q4⟩ | ⟨q1,q2,q3,q4⟩ <;>
    rcases r with ⟨r1,r2,r3,r4⟩ | ⟨r1,r2,r3,r4⟩ <;> omega

/-! ## 3. The data of a move III -/

structure Site (P Q : Knot) (i e f ke kf : Nat) (c : V3) : Prop where
  b : Bend P Q i c
  ne : e ≠ f
  touch : ∀ j, Touch P i c j → j = e ∨ j = f
  xe : Crosses P i e
  xf : Crosses P i f
  xx : Crosses P e f
  ve : ke = i ∨ ke = i+1
  vf : kf = i ∨ kf = i+1
  ye : Crosses Q ke (moved i e)
  yf : Crosses Q kf (moved i f)
  oe : Over P i e ↔ Over Q ke (moved i e)
  og : Over P i f ↔ Over Q kf (moved i f)
  inside : ∃ x y z w r s t : Nat, 0 < r ∧ 0 < s ∧ 0 < t ∧ Hit P e f x y z w ∧
    mix x y (vert P e) (vert P (e+1)) = tri r s t (vert P i) c (vert P (i+1))

theorem site_swap {P Q : Knot} {i e f ke kf : Nat} {c : V3} (S : Site P Q i e f ke kf c) :
    Site P Q i f e kf ke c := by
  refine ⟨S.b,Ne.symm S.ne,fun j h => (S.touch j h).symm,S.xf,S.xe,crosses_symm S.xx,S.vf,
    S.ve,S.yf,S.ye,S.og,S.oe,?_⟩
  obtain ⟨x,y,z,w,r,s,t,pr,ps,pt,h,k⟩ := S.inside
  exact ⟨z,w,x,y,r,s,t,pr,ps,pt,Eq.symm h,(Eq.symm h).trans k⟩

theorem site_of {P Q : Knot} (h : Three P Q) :
    ∃ i e f ke kf c, Site P Q i e f ke kf c ∧
      ¬(Over P i e ∧ Over P e f ∧ Over P f i) ∧
      ¬(Over P i f ∧ Over P f e ∧ Over P e i) := by
  obtain ⟨i,c,e,f,b,ne,touch,⟨xe,ke,ve,ye,oe⟩,⟨xf,kf,vf,yf,og⟩,xx,inside,n1,n2⟩ := h
  exact ⟨i,e,f,ke,kf,c,⟨b,ne,fun j => (touch j).mp,xe,xf,xx,ve,vf,ye,yf,oe,og,inside⟩,n1,n2⟩

theorem cross_ne {P : Knot} {i j : Nat} (h : Crosses P i j) : j ≠ i := by
  intro z
  rw [z] at h
  exact not_self P i h

section
variable {P Q : Knot} {i e f ke kf : Nat} {c : V3}

/-- Edge i is crossed by e and f only. -/
theorem site_old (S : Site P Q i e f ke kf c) {k : Nat} (h : Crosses P i k) :
    k = e ∨ k = f := by
  have ne := cross_ne h
  obtain ⟨_,hk,⟨x,y,u,v,px,py,pu,pv,q⟩,_⟩ := h
  apply S.touch
  refine ⟨hk,ne,u,v,x,0,y,by omega,?_,fun z => by omega⟩
  rw [tri_base]
  exact Eq.symm q

theorem site_edge (S : Site P Q i e f ke kf c) {k : Nat} (hk : k = i ∨ k = i+1)
    (h : Crosses Q k (moved i e)) : k = ke := by
  have nj := cross_ne S.xe
  have y := S.ye
  rcases hk with a | a <;> rcases S.ve with b | b
  · exact a.trans b.symm
  · rw [a] at h
    rw [b] at y
    exact (one_side S.b nj S.xe h y).elim
  · rw [a] at h
    rw [b] at y
    exact (one_side S.b nj S.xe y h).elim
  · exact a.trans b.symm

/-- The two new edges are crossed by e and f only. -/
theorem site_new (S : Site P Q i e f ke kf c) {k m : Nat} (hk : k = i ∨ k = i+1)
    (h : Crosses Q k m) : (m = moved i e ∧ k = ke) ∨ (m = moved i f ∧ k = kf) := by
  have t : ∃ j, m = moved i j ∧ Touch P i c j := by
    rcases hk with a | a
    · rw [a] at h
      exact touch_left S.b h
    · rw [a] at h
      exact touch_right S.b h
  obtain ⟨j,ej,tj⟩ := t
  rcases S.touch j tj with a | a
  · rw [a] at ej
    rw [ej] at h
    exact Or.inl ⟨ej,site_edge S hk h⟩
  · rw [a] at ej
    rw [ej] at h
    exact Or.inr ⟨ej,site_edge (site_swap S) hk h⟩

/-! ## 4. The order on the strand e -/

/-- The plane of the new edge at the common point of e and f. -/
theorem bent_value (S : Site P Q i e f ke kf c) {z1 z2 r s t : Nat} (pr : 0 < r)
    (pt : 0 < t) (k : mix z1 z2 (vert P e) (vert P (e+1)) =
      tri r s t (vert P i) c (vert P (i+1))) :
    ∃ m : Int, 0 < m ∧ (z1 : Int)*d1 Q ke (moved i e)+(z2 : Int)*d2 Q ke (moved i e) =
      m*det (vert P i) c (vert P (i+1)) := by
  obtain ⟨a1,a2⟩ := edge_moved S.b S.xe.2.1 (cross_ne S.xe)
  rcases S.ve with h | h
  · refine ⟨(t : Int),by omega,?_⟩
    have z := congrArg (det (vert P i) c) k
    rw [mix_line,det_line,det_tri,det_back,det_last] at z
    unfold d1 d2
    rw [h,a1,a2,bend_low S.b (Nat.le_refl i),bend_mid S.b]
    omega
  · refine ⟨(r : Int),by omega,?_⟩
    have z := congrArg (det c (vert P (i+1))) k
    rw [mix_line,det_line,det_tri,det_back,det_last,
      det_wheel (vert P i) c (vert P (i+1))] at z
    unfold d1 d2
    rw [h,a1,a2,bend_mid S.b,
      bend_high S.b (show i < i+1 by omega) S.b.site]
    omega

theorem twist {x p q : Prop} (h : p ↔ ¬q) : (x ↔ p) ↔ ¬(x ↔ q) := by
  rw [h]
  by_cases a : x <;> by_cases b : q <;> simp [a,b]

theorem times_sign {m v : Int} (hm : 0 < m) : 0 < m*v ↔ 0 < v := (pos_scale hm v).1

/-- The visits i and f on the strand e change their order, and the order in P
    is the side of c. -/
theorem order_e (gp : Generic P) (gq : Generic Q) (S : Site P Q i e f ke kf c) :
    (Earlier P e i f ↔ (0 < d2 P i e ↔ 0 < det (vert P i) (vert P (i+1)) c)) ∧
    (Earlier Q (moved i e) ke (moved i f) ↔ ¬Earlier P e i f) := by
  have he := S.xe.2.1
  have hf := S.xf.2.1
  have ni := cross_ne S.xe
  have nf := cross_ne S.xf
  have wide := S.b.wide
  obtain ⟨z1,z2,z,w,r,s,t,pr,ps,pt,h,k⟩ := S.inside
  have v1 : (z1 : Int)*d1 P i e+(z2 : Int)*d2 P i e =
      (s : Int)*det (vert P i) (vert P (i+1)) c := by
    have z := congrArg (det (vert P i) (vert P (i+1))) k
    rw [mix_line,det_line,det_tri,det_back,det_last] at z
    unfold d1 d2
    omega
  have odd := det_odd (vert P i) c (vert P (i+1))
  have sp := times_sign (m := (s : Int)) (v := det (vert P i) (vert P (i+1)) c) (by omega)
  have pos : 0 < z1+z2 := by
    apply Nat.pos_of_ne_zero
    intro zero
    have e1 : z1 = 0 := by omega
    have e2 : z2 = 0 := by omega
    have nz : (s : Int)*det (vert P i) (vert P (i+1)) c ≠ 0 :=
      Int.mul_ne_zero (by omega) (by omega)
    apply nz
    rw [← v1,e1,e2]
    simp
  obtain ⟨m,hm,v2⟩ := bent_value S pr pt k
  have tp := times_sign (v := det (vert P i) c (vert P (i+1))) hm
  obtain ⟨a1,a2⟩ := edge_moved S.b he ni
  obtain ⟨b1,b2⟩ := edge_moved S.b hf nf
  have h' : Hit Q (moved i e) (moved i f) z1 z2 z w := by
    unfold Hit at h ⊢
    rw [a1,a2,b1,b2]
    exact h
  have cq : Crosses Q (moved i e) (moved i f) := (cross_old S.b he ni hf nf).mpr S.xx
  have apart' : ke ≠ moved i f := by
    have x := moved_ne nf
    rcases S.ve with y | y <;> omega
  have p1 := (early_side gp (crosses_symm S.xe) S.xx (Ne.symm nf) pos h).2
  have p2 := (early_side gq (crosses_symm S.ye) cq apart' pos h').2
  have hand := (bent_hand S.b ni S.xe S.ve S.ye).1
  rw [v1,sp] at p1
  rw [v2,tp,hand] at p2
  refine ⟨p1,?_⟩
  rw [p1,p2]
  refine twist ?_
  constructor <;> intro x <;> omega

/-! ## 5. The order on edge i -/

theorem order_i (gp : Generic P) (gq : Generic Q) (S : Site P Q i e f ke kf c)
    (h : Earlier P i e f) : Before Q (kf,moved i f) (ke,moved i e) := by
  have he := S.xe.2.1
  have hf := S.xf.2.1
  have ni := cross_ne S.xe
  have nf := cross_ne S.xf
  have ne := S.ne
  have S' := site_swap S
  have cq : Crosses Q (moved i e) (moved i f) := (cross_old S.b he ni hf nf).mpr S.xx
  have ne' : moved i e ≠ moved i f := fun z => ne (moved_inj z)
  have t1 := third_order gp S.xe S.xf S.xx ne ni
  have f2 := (order_e gp gq S').2
  have h1 := (bent_hand S.b ni S.xe S.ve S.ye).1
  have hx : 0 < d2 Q (moved i e) (moved i f) ↔ 0 < d2 P e f := by
    rw [(same_d S.b he ni hf nf).2]
  have sameEdge : ke = kf → Earlier Q ke (moved i f) (moved i e) := by
    intro q
    have yf := S.yf
    rw [← q] at yf f2
    have nk : moved i e ≠ ke := by
      have x := moved_ne ni
      rcases S.ve with y | y <;> omega
    have t2 := third_order gq S.ye yf cq ne' nk
    rw [h1,hx,f2] at t2
    rw [early_turn gq S.ye yf ne',t2]
    have t1 := t1.mp h
    exact knot_two t1
  rcases S.ve with a | a <;> rcases S.vf with b | b
  · refine Or.inr ⟨b.trans a.symm,?_⟩
    have x := sameEdge (a.trans b.symm)
    rw [a.trans b.symm] at x
    exact x
  · -- e leaves through a c and f through c b: f comes first on a b
    exfalso
    have yf := S.yf
    have ye := S.ye
    rw [b] at yf f2
    rw [a] at ye
    obtain ⟨_,_,⟨y1,y2,w1,w2,p1,p2,p3,p4,g1⟩,_⟩ := id S.xf
    obtain ⟨_,_,⟨u1,u2,r1,r2,q1,q2,q3,q4,g2⟩,_⟩ := id yf
    have g1' : Hit P f i w1 w2 y1 y2 := Eq.symm g1
    have g2' : Hit Q (moved i f) (i+1) r1 r2 u1 u2 := Eq.symm g2
    have on_i := (early_side gp S.xe S.xf ne (by omega) g1).2
    have on_f := (early_side gp (crosses_symm S.xx) (crosses_symm S.xf) ni (by omega) g1').2
    have far : moved i e ≠ i+1 := (moved_ne ni).2
    have on_f' := (early_side gq (crosses_symm cq) (crosses_symm yf) far (by omega) g2').2
    rw [← seen g1,early_turn gp (crosses_symm S.xf) (crosses_symm S.xx) (Ne.symm ni)] at on_f
    rw [← seen g2,hx,early_turn gq (crosses_symm yf) (crosses_symm cq) (Ne.symm far),f2]
      at on_f'
    obtain ⟨v1,v2,v3,v4⟩ := bent_d S.b he ni
    rw [v3,v4] at on_f'
    have s1 := ((crosses_pat P i e).mp S.xe).2.2
    have s2 := ((crosses_pat Q i (moved i e)).mp ye).2.2
    have low : 0 < d2 P e i ↔ 0 < (u1 : Int)*det (vert P e) (vert P (e+1)) c+
        (u2 : Int)*d2 P e i := by
      have o1 : (0 : Int) < (u1 : Int) := by omega
      have o2 : (0 : Int) < (u2 : Int) := by omega
      have m1 := pos_scale o1 (det (vert P e) (vert P (e+1)) c)
      have m2 := pos_scale o2 (d2 P e i)
      rcases s1 with ⟨_,_,x3,x4⟩ | ⟨x1,x2,_,_⟩ <;>
        rcases s2 with ⟨_,_,y3,y4⟩ | ⟨y1',y2',_,_⟩
      · have n1 := m1.2.mpr (show det (vert P e) (vert P (e+1)) c < 0 by omega)
        have n2 := m2.2.mpr x4
        constructor <;> intro z <;> omega
      · exfalso
        omega
      · exfalso
        omega
      · have n1 := m1.1.mpr (show 0 < det (vert P e) (vert P (e+1)) c by omega)
        have n2 := m2.1.mpr x2
        constructor <;> intro z <;> omega
    have on_i := on_i.mp h
    rw [← low] at on_f'
    exact knot_three on_i on_f on_f'
  · refine Or.inl ?_
    show kf < ke
    omega
  · refine Or.inr ⟨b.trans a.symm,?_⟩
    have x := sameEdge (a.trans b.symm)
    rw [a.trans b.symm] at x
    exact x

/-! ## 6. The other visits of the strand e -/

theorem new_point (S : Site P Q i e f ke kf c) : ∃ x y u v r s t : Nat,
    0 < x ∧ 0 < y ∧ Hit Q (moved i e) ke x y u v ∧ 0 < s ∧
    mix x y (vert Q (moved i e)) (vert Q (moved i e+1)) =
      tri r s t (vert P i) c (vert P (i+1)) := by
  obtain ⟨_,_,⟨u,v,x,y,pu,pv,px,py,h⟩,_⟩ := id S.ye
  rcases S.ve with a | a
  · rw [a] at h ⊢
    exact ⟨x,y,u,v,u,v,0,px,py,Eq.symm h,pv,on_left S.b h⟩
  · rw [a] at h ⊢
    exact ⟨x,y,u,v,0,u,v,px,py,Eq.symm h,pu,on_right S.b h⟩

theorem order_far (gp : Generic P) (gq : Generic Q) (S : Site P Q i e f ke kf c) {k : Nat}
    (ck : Crosses P e k) (nk : k ≠ i) (nf : k ≠ f) :
    Earlier P e i k ↔ Earlier Q (moved i e) ke (moved i k) := by
  have he := S.xe.2.1
  have ni := cross_ne S.xe
  have hk := ck.2.1
  have cq : Crosses Q (moved i e) (moved i k) := (cross_old S.b he ni hk nk).mpr ck
  have bi := crosses_symm S.xe
  have bq := crosses_symm S.ye
  obtain ⟨a1,a2⟩ := edge_moved S.b he ni
  obtain ⟨b1,b2⟩ := edge_moved S.b hk nk
  obtain ⟨n1,n2⟩ := moved_ne nk
  have nq : ke ≠ moved i k := by
    rcases S.ve with y | y <;> omega
  obtain ⟨_,_,⟨r0,t0,x,y,pr,pt,px,py,h⟩,_⟩ := id S.xe
  obtain ⟨x',y',u',v',r',s',t',px',py',h',ps',p'⟩ := new_point S
  obtain ⟨_,_,⟨X,Y,u,v,pX,pY,pu,pv,q⟩,_⟩ := id ck
  have hi : Hit P e i x y r0 t0 := Eq.symm h
  have p : mix x y (vert Q (moved i e)) (vert Q (moved i e+1)) =
      tri r0 0 t0 (vert P i) c (vert P (i+1)) := by
    rw [a1,a2,tri_base]
    exact hi
  have q' : Hit Q (moved i e) (moved i k) X Y u v := by
    unfold Hit at q ⊢
    rw [a1,a2,b1,b2]
    exact q
  have d := gp.double e i k x y r0 t0 X Y u v bi ck (Ne.symm nk) (by omega) (by omega) hi q
  have d' := gq.double (moved i e) ke (moved i k) x' y' u' v' X Y u v bq cq nq (by omega)
    (by omega) h' q'
  have bad : (∃ j, moved i k = moved i j ∧ Touch P i c j) → False := by
    rintro ⟨j,ej,tj⟩
    have z := moved_inj ej
    rw [← z] at tj
    rcases S.touch k tj with w | w
    · exact cross_ne ck w
    · exact nf w
  rw [early_param bi ck (by omega) (by omega) hi q,
    early_param bq cq (by omega) (by omega) h' q']
  have c1 := Nat.mul_comm x Y
  have c2 := Nat.mul_comm X y
  have c3 := Nat.mul_comm x' Y
  have c4 := Nat.mul_comm X y'
  constructor
  · intro l
    apply Classical.byContradiction
    intro no
    exact bad (amid_touch S.b cq.2.1 n1 n2 p p' q' px pX (by omega) (Or.inr ps') (by omega)
      (by omega))
  · intro l
    apply Classical.byContradiction
    intro no
    exact bad (amid_touch S.b cq.2.1 n1 n2 p' p q' px' pX (by omega) (Or.inl ps') (by omega)
      (by omega))

end

/-! ## 7. Corresponding visits -/

/-- The edge of Q that carries the visit (a,b) of P. -/
def carry3 (i e ke kf a b : Nat) : Nat := if a = i then (if b = e then ke else kf) else moved i a

theorem carry_e (i e ke kf : Nat) : carry3 i e ke kf i e = ke := by
  unfold carry3
  rw [ite_eq_left (rfl : i = i)]
  exact ite_eq_left (rfl : e = e)

theorem carry_f {i e f : Nat} (ne : e ≠ f) (ke kf : Nat) : carry3 i e ke kf i f = kf := by
  unfold carry3
  rw [ite_eq_left (rfl : i = i)]
  exact ite_eq_right (Ne.symm ne)

theorem carry_o {i a : Nat} (h : a ≠ i) (e ke kf b : Nat) :
    carry3 i e ke kf a b = moved i a := by
  unfold carry3
  exact ite_eq_right h

theorem carry_i {i e ke kf : Nat} (ve : ke = i ∨ ke = i+1) (vf : kf = i ∨ kf = i+1) (b : Nat) :
    carry3 i e ke kf i b = i ∨ carry3 i e ke kf i b = i+1 := by
  unfold carry3
  rw [ite_eq_left (rfl : i = i)]
  by_cases h : b = e
  · rw [ite_eq_left h]
    exact ve
  · rw [ite_eq_right h]
    exact vf

theorem carry_first {i e ke kf a b a' b' : Nat} (ve : ke = i ∨ ke = i+1)
    (vf : kf = i ∨ kf = i+1) (h : carry3 i e ke kf a b = carry3 i e ke kf a' b') :
    a = a' := by
  by_cases x : a = i <;> by_cases y : a' = i
  · exact x.trans y.symm
  · exfalso
    rw [x,carry_o y] at h
    have u := carry_i (e := e) ve vf b
    have v := moved_ne y
    omega
  · exfalso
    rw [y,carry_o x] at h
    have u := carry_i (e := e) ve vf b'
    have v := moved_ne x
    omega
  · rw [carry_o x,carry_o y] at h
    exact moved_inj h

theorem carry_mono {i e ke kf a b a' b' : Nat} (ve : ke = i ∨ ke = i+1)
    (vf : kf = i ∨ kf = i+1) (h : a < a') :
    carry3 i e ke kf a b < carry3 i e ke kf a' b' := by
  by_cases x : a = i <;> by_cases y : a' = i
  · omega
  · have u := carry_i (e := e) ve vf b
    have v : moved i a' = a'+1 := by
      unfold moved
      exact ite_eq_right (by omega)
    rw [x,carry_o y,v]
    omega
  · have u := carry_i (e := e) ve vf b'
    have v : moved i a = a := by
      unfold moved
      exact ite_eq_left (by omega)
    rw [y,carry_o x,v]
    omega
  · rw [carry_o x,carry_o y]
    exact (moved_mono i a a').mpr h

section
variable {P Q : Knot} {i e f ke kf : Nat} {c : V3}

theorem site_cases (S : Site P Q i e f ke kf c) {a b : Nat} (h : Crosses P a b) :
    (a = i ∧ b = e) ∨ (a = i ∧ b = f) ∨ (a = e ∧ b = i) ∨ (a = f ∧ b = i) ∨
      (a ≠ i ∧ b ≠ i) := by
  by_cases x : a = i
  · rw [x] at h
    rcases site_old S h with y | y
    · exact Or.inl ⟨x,y⟩
    · exact Or.inr (Or.inl ⟨x,y⟩)
  · by_cases y : b = i
    · rw [y] at h
      rcases site_old S (crosses_symm h) with z | z
      · exact Or.inr (Or.inr (Or.inl ⟨z,y⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨z,y⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨x,y⟩)))

theorem site_twin (gp : Generic P) (gq : Generic Q) (S : Site P Q i e f ke kf c) :
    Twin P Q (carry3 i e ke kf) := by
  have ni := cross_ne S.xe
  have nf := cross_ne S.xf
  have ge := carry_e i e ke kf
  have gf := carry_f (i := i) S.ne ke kf
  have oe : carry3 i e ke kf e i = moved i e := carry_o ni e ke kf i
  have og : carry3 i e ke kf f i = moved i f := carry_o nf e ke kf i
  have up : ∀ a b, Crosses P a b →
      Crosses Q (carry3 i e ke kf a b) (carry3 i e ke kf b a) := by
    intro a b h
    rcases site_cases S h with ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩
    · rw [x,y,ge,oe]
      exact S.ye
    · rw [x,y,gf,og]
      exact S.yf
    · rw [x,y,ge,oe]
      exact crosses_symm S.ye
    · rw [x,y,gf,og]
      exact crosses_symm S.yf
    · rw [carry_o x,carry_o y]
      exact (cross_old S.b h.1 x h.2.1 y).mpr h
  refine ⟨up,?_,?_,?_,?_⟩
  · intro a b o
    have h := o.1
    rcases site_cases S h with ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩
    · rw [x,y] at o
      rw [x,y,ge,oe]
      exact S.oe.mp o
    · rw [x,y] at o
      rw [x,y,gf,og]
      exact S.og.mp o
    · rw [x,y] at o
      rw [x,y,ge,oe]
      exact (over_flip gq S.ye).mpr (fun z => (over_flip gp S.xe).mp o (S.oe.mpr z))
    · rw [x,y] at o
      rw [x,y,gf,og]
      exact (over_flip gq S.yf).mpr (fun z => (over_flip gp S.xf).mp o (S.og.mpr z))
    · rw [carry_o x,carry_o y]
      exact (over_old S.b h.1 x h.2.1 y).mpr o
  · intro a b h
    rcases site_cases S h with ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩
    · rw [x,y,ge,oe]
      exact (bent_hand S.b ni S.xe S.ve S.ye).1
    · rw [x,y,gf,og]
      exact (bent_hand S.b nf S.xf S.vf S.yf).1
    · rw [x,y,ge,oe]
      exact (bent_hand S.b ni S.xe S.ve S.ye).2
    · rw [x,y,gf,og]
      exact (bent_hand S.b nf S.xf S.vf S.yf).2
    · rw [carry_o x,carry_o y,(same_d S.b h.1 x h.2.1 y).2]
  · intro a b a' b' _ _ x y
    exact ⟨carry_first S.ve S.vf x,carry_first S.ve S.vf y⟩
  · intro x y h
    by_cases hx : x = i ∨ x = i+1
    · rcases site_new S hx h with ⟨a,b⟩ | ⟨a,b⟩
      · exact ⟨i,e,S.xe,ge.trans b.symm,oe.trans a.symm⟩
      · exact ⟨i,f,S.xf,gf.trans b.symm,og.trans a.symm⟩
    by_cases hy : y = i ∨ y = i+1
    · rcases site_new S hy (crosses_symm h) with ⟨a,b⟩ | ⟨a,b⟩
      · exact ⟨e,i,crosses_symm S.xe,oe.trans a.symm,ge.trans b.symm⟩
      · exact ⟨f,i,crosses_symm S.xf,og.trans a.symm,gf.trans b.symm⟩
    obtain ⟨j,hj,nj,ej⟩ := old_edge S.b h.1 (fun z => hx (Or.inl z)) (fun z => hx (Or.inr z))
    obtain ⟨k,hk,nk,ek⟩ := old_edge S.b h.2.1 (fun z => hy (Or.inl z)) (fun z => hy (Or.inr z))
    rw [ej,ek] at h
    exact ⟨j,k,(cross_old S.b hj nj hk nk).mp h,(carry_o nj e ke kf k).trans ej.symm,
      (carry_o nk e ke kf j).trans ek.symm⟩

/-! ## 8. The three pairs -/

theorem pair_ne {a b a' b' : Nat} (h : a ≠ a' ∨ b ≠ b') :
    ((a,b) : Nat × Nat) ≠ (a',b') := by
  intro z
  have x : a = a' := congrArg Prod.fst z
  have y : b = b' := congrArg Prod.snd z
  omega

theorem sw_shape {a j a' k : Nat} (h : Sw6 ((i,e) : Nat × Nat) (i,f) (other (i,e)) (e,f)
      (other (i,f)) (other (e,f)) (a,j) (a',k)) :
    (a = i ∧ j = e ∧ a' = i ∧ k = f) ∨ (a = i ∧ j = f ∧ a' = i ∧ k = e) ∨
    (a = e ∧ j = i ∧ a' = e ∧ k = f) ∨ (a = e ∧ j = f ∧ a' = e ∧ k = i) ∨
    (a = f ∧ j = i ∧ a' = f ∧ k = e) ∨ (a = f ∧ j = e ∧ a' = f ∧ k = i) := by
  have part : ∀ {p q r s : Nat}, ((p,q) : Nat × Nat) = (r,s) → p = r ∧ q = s :=
    fun z => ⟨congrArg Prod.fst z,congrArg Prod.snd z⟩
  rcases h with ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩
  · have x := part x
    have y := part y
    exact Or.inl ⟨x.1,x.2,y.1,y.2⟩
  · have x := part x
    have y := part y
    exact Or.inr (Or.inl ⟨x.1,x.2,y.1,y.2⟩)
  · have x := part (r := e) (s := i) x
    have y := part y
    exact Or.inr (Or.inr (Or.inl ⟨x.1,x.2,y.1,y.2⟩))
  · have x := part x
    have y := part (r := e) (s := i) y
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨x.1,x.2,y.1,y.2⟩)))
  · have x := part (r := f) (s := i) x
    have y := part (r := f) (s := e) y
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x.1,x.2,y.1,y.2⟩))))
  · have x := part (r := f) (s := e) x
    have y := part (r := f) (s := i) y
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨x.1,x.2,y.1,y.2⟩))))

/-- Two visits of the strand e, one of them with edge i. -/
theorem strand_order (gp : Generic P) (gq : Generic Q) (S : Site P Q i e f ke kf c)
    {k : Nat} (ck : Crosses P e k) (nk : k ≠ i) :
    (Earlier P e i k → (k = f → Earlier Q (moved i e) (moved i k) ke) ∧
      (k ≠ f → Earlier Q (moved i e) ke (moved i k))) ∧
    (Earlier P e k i → (k = f → Earlier Q (moved i e) ke (moved i k)) ∧
      (k ≠ f → Earlier Q (moved i e) (moved i k) ke)) := by
  have he := S.xe.2.1
  have ni := cross_ne S.xe
  have cq : Crosses Q (moved i e) (moved i k) :=
    (cross_old S.b he ni ck.2.1 nk).mpr ck
  have bi := crosses_symm S.xe
  have bq := crosses_symm S.ye
  have nq : ke ≠ moved i k := by
    have x := moved_ne nk
    rcases S.ve with y | y <;> omega
  have t1 := early_turn gp bi ck (Ne.symm nk)
  have t2 := early_turn gq bq cq nq
  have near := (order_e gp gq S).2
  constructor
  · intro h
    constructor
    · intro z
      rw [t2,z,near]
      rw [z] at h
      exact fun w => w h
    · intro z
      exact (order_far gp gq S ck nk z).mp h
  · intro h
    have h' := t1.mp h
    constructor
    · intro z
      rw [z] at h' ⊢
      exact near.mpr h'
    · intro z
      rw [t2]
      exact fun w => h' ((order_far gp gq S ck nk z).mpr w)

/-- The order of any two visits after the move. -/
theorem site_order (gp : Generic P) (gq : Generic Q) (S : Site P Q i e f ke kf c)
    {a j a' k : Nat} (cs : Crosses P a j) (cu : Crosses P a' k)
    (h : Before P (a,j) (a',k)) :
    (¬Sw6 ((i,e) : Nat × Nat) (i,f) (other (i,e)) (e,f) (other (i,f)) (other (e,f))
        (a,j) (a',k) →
      Before Q (carry3 i e ke kf a j,carry3 i e ke kf j a)
        (carry3 i e ke kf a' k,carry3 i e ke kf k a')) ∧
    (Sw6 ((i,e) : Nat × Nat) (i,f) (other (i,e)) (e,f) (other (i,f)) (other (e,f))
        (a,j) (a',k) →
      Before Q (carry3 i e ke kf a' k,carry3 i e ke kf k a')
        (carry3 i e ke kf a j,carry3 i e ke kf j a)) := by
  have ni := cross_ne S.xe
  have nf := cross_ne S.xf
  have ne := S.ne
  have ge := carry_e i e ke kf
  have gf := carry_f (i := i) S.ne ke kf
  have S' := site_swap S
  have whole : Before P (a,j) (a',k) := h
  rcases after_at h with lt | ⟨eq,h⟩
  · have lt : a < a' := lt
    refine ⟨fun _ => Or.inl (carry_mono S.ve S.vf lt),?_⟩
    intro z
    have := sw_shape z
    omega
  have eq : a = a' := eq
  have h : Earlier P a j k := h
  rw [← eq] at cu whole ⊢
  have njk : j ≠ k := by
    intro z
    rw [z] at whole
    exact before_asym (s := (a,k)) (t := (a,k)) cu cu whole whole
  by_cases x : a = i
  · rw [x] at cs cu h ⊢
    have pe : Sw6 ((i,e) : Nat × Nat) (i,f) (other (i,e)) (e,f) (other (i,f)) (other (e,f))
        (i,e) (i,f) := Or.inl ⟨rfl,rfl⟩
    rcases site_old S cs with y | y <;> rcases site_old S cu with z | z
    · exact absurd (y.trans z.symm) njk
    · rw [y,z] at h ⊢
      refine ⟨fun no => absurd pe no,fun _ => ?_⟩
      rw [ge,gf,carry_o ni,carry_o nf]
      exact order_i gp gq S h
    · rw [y,z] at h ⊢
      refine ⟨fun no => absurd (sw_symm pe) no,fun _ => ?_⟩
      rw [ge,gf,carry_o ni,carry_o nf]
      exact order_i gp gq S' h
    · exact absurd (y.trans z.symm) njk
  rw [carry_o x,carry_o x]
  by_cases y : j = i
  · have nk : k ≠ i := fun z => njk (y.trans z.symm)
    rw [y] at cs h ⊢
    rw [carry_o nk]
    rcases site_old S (crosses_symm cs) with z | z
    · rw [z] at cu h ⊢
      rw [ge]
      have o := (strand_order gp gq S cu nk).1 h
      constructor
      · intro no
        refine Or.inr ⟨rfl,o.2 ?_⟩
        intro w
        apply no
        rw [w]
        exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))
      · intro yes
        refine Or.inr ⟨rfl,o.1 ?_⟩
        have := sw_shape yes
        omega
    · rw [z] at cu h ⊢
      rw [gf]
      have o := (strand_order gp gq S' cu nk).1 h
      constructor
      · intro no
        refine Or.inr ⟨rfl,o.2 ?_⟩
        intro w
        apply no
        rw [w]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))
      · intro yes
        refine Or.inr ⟨rfl,o.1 ?_⟩
        have := sw_shape yes
        omega
  by_cases w : k = i
  · rw [w] at cu h ⊢
    rw [carry_o y]
    rcases site_old S (crosses_symm cu) with z | z
    · rw [z] at cs h ⊢
      rw [ge]
      have o := (strand_order gp gq S cs y).2 h
      constructor
      · intro no
        refine Or.inr ⟨rfl,o.2 ?_⟩
        intro v
        apply no
        rw [v]
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))
      · intro yes
        refine Or.inr ⟨rfl,o.1 ?_⟩
        have := sw_shape yes
        omega
    · rw [z] at cs h ⊢
      rw [gf]
      have o := (strand_order gp gq S' cs y).2 h
      constructor
      · intro no
        refine Or.inr ⟨rfl,o.2 ?_⟩
        intro v
        apply no
        rw [v]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))))
      · intro yes
        refine Or.inr ⟨rfl,o.1 ?_⟩
        have := sw_shape yes
        omega
  rw [carry_o y,carry_o w]
  refine ⟨fun _ => Or.inr ⟨rfl,early_old S.b cs.1 x cs.2.1 y cu.2.1 w h⟩,?_⟩
  intro yes
  have := sw_shape yes
  omega

theorem face_rule3 {s1 s2 s3 x1 x2 x3 w : Prop} (a : s1 ↔ (x1 ↔ (x3 ↔ s3)))
    (b : s2 ↔ (x1 ↔ w)) (d : s3 ↔ (x2 ↔ w)) :
    (s1 ↔ ((x1 ↔ x2) ↔ (x3 ↔ w))) ∧ (s2 ↔ ((x1 ↔ x3) ↔ (x3 ↔ w))) ∧
      (s3 ↔ ((x2 ↔ x3) ↔ (x3 ↔ w))) := by
  rw [a,b,d]
  by_cases p1 : x1 <;> by_cases p2 : x2 <;> by_cases p3 : x3 <;> by_cases p4 : w <;>
    simp [p1,p2,p3,p4]

theorem site_trade (gp : Generic P) (gq : Generic Q) (S : Site P Q i e f ke kf c)
    (n1 : ¬(Over P i e ∧ Over P e f ∧ Over P f i))
    (n2 : ¬(Over P i f ∧ Over P f e ∧ Over P e i)) :
    Trade P Q (carry3 i e ke kf) (i,e) (i,f) (e,f) := by
  have ni := cross_ne S.xe
  have nf := cross_ne S.xf
  have ne := S.ne
  refine ⟨site_twin gp gq S,S.xe,S.xf,S.xx,?_,?_,?_,?_,?_,?_⟩
  · show Apart6 ((i,e) : Nat × Nat) (i,f) (e,i) (e,f) (f,i) (f,e)
    exact ⟨pair_ne (by omega),pair_ne (by omega),pair_ne (by omega),pair_ne (by omega),
      pair_ne (by omega),pair_ne (by omega),pair_ne (by omega),pair_ne (by omega),
      pair_ne (by omega),pair_ne (by omega),pair_ne (by omega),pair_ne (by omega),
      pair_ne (by omega),pair_ne (by omega),pair_ne (by omega)⟩
  · rintro ⟨a,j⟩ ⟨a',k⟩ cs cu h no
    exact (site_order gp gq S cs cu h).1 no
  · rintro ⟨a,j⟩ ⟨a',k⟩ cs cu h yes
    exact (site_order gp gq S cs cu h).2 yes
  · have on : ∀ a j k : Nat, Before P (a,j) (a,k) ↔ Earlier P a j k := by
      intro a j k
      constructor
      · intro h
        rcases after_at h with x | ⟨_,x⟩
        · exact absurd x (Nat.lt_irrefl a)
        · exact x
      · intro h
        exact Or.inr ⟨rfl,h⟩
    have a := third_order gp S.xe S.xf S.xx ne ni
    have b := (order_e gp gq S).1
    have d := (order_e gp gq (site_swap S)).1
    obtain ⟨f1,f2,f3⟩ := face_rule3 a b d
    refine ⟨(0 < d2 P e f ↔ 0 < det (vert P i) (vert P (i+1)) c),?_,?_,?_⟩
    · exact (on i e f).trans f1
    · exact (on e i f).trans f2
    · exact (on f i e).trans f3
  · rintro ⟨x,y,z⟩
    exact n1 ⟨x,y,(over_flip gp S.xf).mpr z⟩
  · rintro ⟨x,y,z⟩
    exact n2 ⟨x,(over_flip gp S.xx).mpr y,(over_flip gp S.xe).mpr z⟩

end

/-- The edge of P from which an edge of Q comes. -/
def lower3 (i a : Nat) : Nat := if a ≤ i then a else a-1

theorem lower_carry {i e ke kf : Nat} (ve : ke = i ∨ ke = i+1) (vf : kf = i ∨ kf = i+1)
    (a b : Nat) : lower3 i (carry3 i e ke kf a b) = a := by
  by_cases x : a = i
  · rw [x]
    have u := carry_i (e := e) ve vf b
    unfold lower3
    split <;> omega
  · rw [carry_o x]
    by_cases y : a < i
    · have v : moved i a = a := by
        unfold moved
        exact ite_eq_left y
      rw [v]
      unfold lower3
      exact ite_eq_left (by omega)
    · have v : moved i a = a+1 := by
        unfold moved
        exact ite_eq_right y
      rw [v]
      unfold lower3
      rw [ite_eq_right (show ¬a+1 ≤ i by omega)] <;> omega

/-- Move III, read from either side. -/
theorem three_turn : ThreeTurn := by
  intro P Q d e gp gq m rd vd re
  rcases m with m | m
  · obtain ⟨i,x,y,ke,kf,c,S,n1,n2⟩ := site_of m
    exact trade_same gp gq (site_trade gp gq S n1 n2) rd vd re
  · obtain ⟨i,x,y,ke,kf,c,S,n1,n2⟩ := site_of m
    have T := site_trade gq gp S n1 n2
    have B := trade_back (h := fun a _ => lower3 i a) gq gp T
      (fun a b _ => lower_carry S.ve S.vf a b)
    exact trade_same gp gq B rd vd re

#print axioms third_order
#print axioms order_e
#print axioms order_i
#print axioms order_far
#print axioms site_trade
#print axioms three_turn
end KT84.Actual
