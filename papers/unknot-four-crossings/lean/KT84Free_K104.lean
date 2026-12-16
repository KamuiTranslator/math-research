import KT84Slip_K103

/- KT03 R25 K104. An edge gets a new vertex in its interior. A crossing on
   that edge goes to one of the two halves. Word and signs do not change.
   With K102 and K103 this proves FreeSame of K72. -/
namespace KT84.Actual
open H7.Raw H7.Raw.Local KT84.Surface
set_option maxHeartbeats 4000000

/-! ## 1. The new polygon -/

/-- Q is P times s+t with the point s a + t b put into edge i = a b. -/
structure Cut (P Q : Knot) (i s t : Nat) : Prop where
  hs : 0 < s
  ht : 0 < t
  site : i+1 < P.length
  len : Q.length = P.length+1
  low : ∀ k, k ≤ i → vert Q k = smul ((s : Int)+(t : Int)) (vert P k)
  mid : vert Q (i+1) = line (s : Int) (t : Int) (vert P i) (vert P (i+1))
  high : ∀ k, i < k → k ≤ P.length → vert Q (k+1) = smul ((s : Int)+(t : Int)) (vert P k)

/-- The side of the new vertex from edge j, up to a positive factor. -/
def tip (P : Knot) (i s t j : Nat) : Int := (s : Int)*d1 P j i+(t : Int)*d2 P j i

/-- The crossing with j lies on the first half of edge i. -/
abbrev Fst (P : Knot) (i s t j : Nat) : Prop :=
  (0 < tip P i s t j ∧ 0 < d2 P j i) ∨ (tip P i s t j < 0 ∧ d2 P j i < 0)

def half (P : Knot) (i s t a b : Nat) : Nat :=
  if a = i then (if Fst P i s t b then i else i+1) else moved i a

theorem det_half1 (a b c : V3) (s t : Int) :
    det (smul (s+t) a) (line s t a b) (smul (s+t) c) = (s+t)*(s+t)*(t*det a b c) := by
  rw [det_scale,det_third,det_second,det_twice]
  grind

theorem det_half2 (a b c : V3) (s t : Int) :
    det (line s t a b) (smul (s+t) b) (smul (s+t) c) = (s+t)*(s+t)*(s*det a b c) := by
  rw [det_scale',det_third,det_first,det_twice]
  grind

theorem det_half3 (a b c d : V3) (s t : Int) :
    det (smul (s+t) c) (smul (s+t) d) (line s t a b) =
      (s+t)*(s+t)*(s*det c d a+t*det c d b) := by
  rw [det_scale,det_scale',det_line]
  grind

section
variable {P Q : Knot} {i s t : Nat}

theorem cut_old (h : Cut P Q i s t) {j : Nat} (hj : j < P.length) (nj : j ≠ i) :
    vert Q (moved i j) = smul ((s : Int)+(t : Int)) (vert P j) ∧
    vert Q (moved i j+1) = smul ((s : Int)+(t : Int)) (vert P (j+1)) := by
  unfold moved
  by_cases k : j < i
  · rw [ite_eq_left k]
    exact ⟨h.low j (by omega),h.low (j+1) (by omega)⟩
  · rw [ite_eq_right k]
    exact ⟨h.high j (by omega) (by omega),h.high (j+1) (by omega) (by omega)⟩

theorem old_old (h : Cut P Q i s t) {a b : Nat} (ha : a < P.length) (na : a ≠ i)
    (hb : b < P.length) (nb : b ≠ i) :
    d1 Q (moved i a) (moved i b) =
      ((s : Int)+(t : Int))*((s : Int)+(t : Int))*((s : Int)+(t : Int))*d1 P a b ∧
    d2 Q (moved i a) (moved i b) =
      ((s : Int)+(t : Int))*((s : Int)+(t : Int))*((s : Int)+(t : Int))*d2 P a b := by
  obtain ⟨a1,a2⟩ := cut_old h ha na
  obtain ⟨b1,b2⟩ := cut_old h hb nb
  unfold d1 d2
  rw [a1,a2,b1,b2,det_cube,det_cube]
  exact ⟨rfl,rfl⟩

theorem new_first (h : Cut P Q i s t) {j : Nat} (hj : j < P.length) (nj : j ≠ i) :
    d1 Q i (moved i j) = ((s : Int)+(t : Int))*((s : Int)+(t : Int))*((t : Int)*d1 P i j) ∧
    d2 Q i (moved i j) = ((s : Int)+(t : Int))*((s : Int)+(t : Int))*((t : Int)*d2 P i j) ∧
    d1 Q (moved i j) i =
      ((s : Int)+(t : Int))*((s : Int)+(t : Int))*((s : Int)+(t : Int))*d1 P j i ∧
    d2 Q (moved i j) i = ((s : Int)+(t : Int))*((s : Int)+(t : Int))*tip P i s t j := by
  obtain ⟨b1,b2⟩ := cut_old h hj nj
  have u := h.low i (Nat.le_refl i)
  have m := h.mid
  simp only [d1,d2,tip]
  rw [b1,b2,u,m]
  exact ⟨det_half1 _ _ _ _ _,det_half1 _ _ _ _ _,det_cube _ _ _ _,det_half3 _ _ _ _ _ _⟩

theorem new_second (h : Cut P Q i s t) {j : Nat} (hj : j < P.length) (nj : j ≠ i) :
    d1 Q (i+1) (moved i j) =
      ((s : Int)+(t : Int))*((s : Int)+(t : Int))*((s : Int)*d1 P i j) ∧
    d2 Q (i+1) (moved i j) =
      ((s : Int)+(t : Int))*((s : Int)+(t : Int))*((s : Int)*d2 P i j) ∧
    d1 Q (moved i j) (i+1) = ((s : Int)+(t : Int))*((s : Int)+(t : Int))*tip P i s t j ∧
    d2 Q (moved i j) (i+1) =
      ((s : Int)+(t : Int))*((s : Int)+(t : Int))*((s : Int)+(t : Int))*d2 P j i := by
  obtain ⟨b1,b2⟩ := cut_old h hj nj
  have site := h.site
  have w := h.high (i+1) (by omega) (by omega)
  have m := h.mid
  simp only [d1,d2,tip]
  rw [b1,b2,w,m]
  exact ⟨det_half2 _ _ _ _ _,det_half2 _ _ _ _ _,det_half3 _ _ _ _ _ _,det_cube _ _ _ _⟩

theorem facts (h : Cut P Q i s t) : 0 < (s : Int) ∧ 0 < (t : Int) ∧
    0 < ((s : Int)+(t : Int))*((s : Int)+(t : Int)) ∧
    0 < ((s : Int)+(t : Int))*((s : Int)+(t : Int))*((s : Int)+(t : Int)) := by
  have a := h.hs
  have b := h.ht
  have n : 0 < (s : Int)+(t : Int) := by omega
  exact ⟨by omega,by omega,Int.mul_pos n n,Int.mul_pos (Int.mul_pos n n) n⟩

theorem moved_len (h : Cut P Q i s t) {j : Nat} (hj : j < P.length) :
    moved i j < Q.length := by
  have l := h.len
  unfold moved
  split <;> omega

/-! ## 2. The new vertex is on no other edge -/

theorem tip_line {u v x y N s t a b c d : Int} (h : a*u+b*v = c*x+d*y) (e : a*t = b*s) :
    0*(N*u)+N*a*(s*u+t*v) = s*c*(N*x)+s*d*(N*y) := by
  calc 0*(N*u)+N*a*(s*u+t*v) = N*(s*(a*u)+(a*t)*v) := by grind
    _ = N*(s*(a*u)+(b*s)*v) := by rw [e]
    _ = N*s*(a*u+b*v) := by grind
    _ = N*s*(c*x+d*y) := by rw [h]
    _ = s*c*(N*x)+s*d*(N*y) := by grind

theorem tip_hit {u v x y : V3} {N s t a b c d : Int} (h : line a b u v = line c d x y)
    (e : a*t = b*s) : line 0 (N*a) (smul N u) (line s t u v) =
      line (s*c) (s*d) (smul N x) (smul N y) := by
  simp only [line,plus,smul,V3.mk.injEq] at h ⊢
  obtain ⟨h1,h2,h3⟩ := h
  exact ⟨tip_line h1 e,tip_line h2 e,tip_line h3 e⟩

theorem tip_ne (h : Cut P Q i s t) (g : Generic Q) {j : Nat} (c : Crosses P i j)
    (nj : j ≠ i) : tip P i s t j ≠ 0 := by
  intro z
  have hj := c.2.1
  have nz := (signs_nonzero ((crosses_sg P i j).mp c).2.2).2.2.2
  obtain ⟨_,_,⟨a,b,x,y,pa,pb,px,py,hit⟩,_⟩ := id c
  have r := (relations hit).2.1
  obtain ⟨hs,ht,n2,_⟩ := facts h
  have e : (a : Int)*(t : Int) = (b : Int)*(s : Int) := by
    unfold tip at z
    have p : ((a : Int)*(t : Int)-(b : Int)*(s : Int))*d2 P j i = 0 := by
      calc ((a : Int)*(t : Int)-(b : Int)*(s : Int))*d2 P j i =
          (a : Int)*((s : Int)*d1 P j i+(t : Int)*d2 P j i) -
            (s : Int)*((a : Int)*d1 P j i+(b : Int)*d2 P j i) := by grind
        _ = 0 := by rw [z,r,Int.mul_zero,Int.mul_zero] <;> rfl
    have q := (Int.mul_eq_zero.mp p).resolve_right nz
    omega
  have hit' : line (a : Int) (b : Int) (vert P i) (vert P (i+1)) =
      line (x : Int) (y : Int) (vert P j) (vert P (j+1)) := hit
  have k := tip_hit (N := (s : Int)+(t : Int)) hit' e
  have l := h.len
  have site := h.site
  have hq : Hit Q i (moved i j) 0 ((s+t)*a) (s*x) (s*y) := by
    obtain ⟨b1,b2⟩ := cut_old h hj nj
    unfold Hit
    rw [mix_line,mix_line,b1,b2,h.low i (Nat.le_refl i),h.mid,Int.natCast_mul,
      Int.natCast_mul,Int.natCast_mul,Int.natCast_add]
    exact k
  have pos : 0 < 0+(s+t)*a := by
    have := Nat.mul_pos (show 0 < s+t by omega) pa
    omega
  have sx := Nat.mul_pos (show 0 < s by omega) px
  have sy := Nat.mul_pos (show 0 < s by omega) py
  rcases g.meet i (moved i j) _ _ _ _ (by omega) (moved_len h hj) (moved_ne nj).1.symm pos hq
    with cr | ⟨_,_,w⟩ | ⟨_,w,_⟩
  · have w := (signs_nonzero ((crosses_sg Q _ _).mp cr).2.2).2.2.2
    rw [(new_first h hj nj).2.2.2,z,Int.mul_zero] at w
    exact w rfl
  · omega
  · omega

/-! ## 3. Crossings correspond -/

theorem match_old (h : Cut P Q i s t) {a b : Nat} (ha : a < P.length) (na : a ≠ i)
    (hb : b < P.length) (nb : b ≠ i) : Match P Q a b (moved i a) (moved i b) := by
  obtain ⟨_,_,_,n3⟩ := facts h
  obtain ⟨x1,x2⟩ := old_old h ha na hb nb
  obtain ⟨y1,y2⟩ := old_old h hb nb ha na
  refine ⟨?_,?_,_,n3,?_,?_⟩
  · rintro ⟨p1,p2,p3,p4⟩
    unfold Pat
    rw [x1,x2,y1,y2]
    exact ⟨(pos_scale n3 _).2.mpr p1,(pos_scale n3 _).1.mpr p2,(pos_scale n3 _).1.mpr p3,
      (pos_scale n3 _).2.mpr p4⟩
  · rintro ⟨p1,p2,p3,p4⟩
    unfold Pat
    rw [x1,x2,y1,y2]
    exact ⟨(pos_scale n3 _).2.mpr p1,(pos_scale n3 _).1.mpr p2,(pos_scale n3 _).1.mpr p3,
      (pos_scale n3 _).2.mpr p4⟩
  · unfold gap
    rw [x1,x2,Int.mul_sub]
  · unfold gap
    rw [y1,y2,Int.mul_sub]

theorem match_first (h : Cut P Q i s t) {j : Nat} (hj : j < P.length) (nj : j ≠ i)
    (f : Fst P i s t j) : Match P Q i j i (moved i j) := by
  unfold Fst at f
  obtain ⟨hs,ht,n2,n3⟩ := facts h
  obtain ⟨x1,x2,y1,y2⟩ := new_first h hj nj
  refine ⟨?_,?_,((s : Int)+(t : Int))*((s : Int)+(t : Int))*(t : Int),Int.mul_pos n2 ht,
    ?_,?_⟩
  · rintro ⟨p1,p2,p3,p4⟩
    unfold Pat
    rw [x1,x2,y1,y2]
    exact ⟨(pos_scale n2 _).2.mpr ((pos_scale ht _).2.mpr p1),
      (pos_scale n2 _).1.mpr ((pos_scale ht _).1.mpr p2),(pos_scale n3 _).1.mpr p3,
      (pos_scale n2 _).2.mpr (by omega)⟩
  · rintro ⟨p1,p2,p3,p4⟩
    unfold Pat
    rw [x1,x2,y1,y2]
    exact ⟨(pos_scale n3 _).2.mpr p1,(pos_scale n2 _).1.mpr (by omega),
      (pos_scale n2 _).1.mpr ((pos_scale ht _).1.mpr p3),
      (pos_scale n2 _).2.mpr ((pos_scale ht _).2.mpr p4)⟩
  · unfold gap
    rw [x1,x2]
    grind
  · unfold gap
    rw [y1,y2]
    unfold tip
    grind

theorem match_second (h : Cut P Q i s t) (g : Generic Q) {j : Nat} (c : Crosses P i j)
    (nj : j ≠ i) (f : ¬Fst P i s t j) : Match P Q i j (i+1) (moved i j) := by
  have hj := c.2.1
  have z := tip_ne h g c nj
  unfold Fst at f
  obtain ⟨hs,ht,n2,n3⟩ := facts h
  obtain ⟨x1,x2,y1,y2⟩ := new_second h hj nj
  refine ⟨?_,?_,((s : Int)+(t : Int))*((s : Int)+(t : Int))*(s : Int),Int.mul_pos n2 hs,
    ?_,?_⟩
  · rintro ⟨p1,p2,p3,p4⟩
    unfold Pat
    rw [x1,x2,y1,y2]
    exact ⟨(pos_scale n2 _).2.mpr ((pos_scale hs _).2.mpr p1),
      (pos_scale n2 _).1.mpr ((pos_scale hs _).1.mpr p2),
      (pos_scale n2 _).1.mpr (by omega),(pos_scale n3 _).2.mpr p4⟩
  · rintro ⟨p1,p2,p3,p4⟩
    unfold Pat
    rw [x1,x2,y1,y2]
    exact ⟨(pos_scale n2 _).2.mpr (by omega),(pos_scale n3 _).1.mpr p2,
      (pos_scale n2 _).1.mpr ((pos_scale hs _).1.mpr p3),
      (pos_scale n2 _).2.mpr ((pos_scale hs _).2.mpr p4)⟩
  · unfold gap
    rw [x1,x2]
    grind
  · unfold gap
    rw [y1,y2]
    unfold tip
    grind

theorem half_old {a b : Nat} (na : a ≠ i) : half P i s t a b = moved i a := by
  unfold half
  rw [ite_eq_right na]

theorem half_first {b : Nat} (f : Fst P i s t b) : half P i s t i b = i := by
  unfold half
  rw [ite_eq_left (rfl : i = i),ite_eq_left f]

theorem half_second {b : Nat} (f : ¬Fst P i s t b) : half P i s t i b = i+1 := by
  unfold half
  rw [ite_eq_left (rfl : i = i),ite_eq_right f]

theorem half_at (b : Nat) : half P i s t i b = i ∨ half P i s t i b = i+1 := by
  by_cases f : Fst P i s t b
  · exact Or.inl (half_first f)
  · exact Or.inr (half_second f)

theorem off_edge {a b : Nat} (c : Crosses P a b) (e : a = i) : b ≠ i := by
  intro k
  rw [e,k] at c
  exact self_free c

theorem half_match (h : Cut P Q i s t) (g : Generic Q) {a b : Nat} (c : Crosses P a b) :
    Match P Q a b (half P i s t a b) (half P i s t b a) := by
  by_cases ha : a = i
  · have nb := off_edge c ha
    subst ha
    rw [half_old nb]
    by_cases f : Fst P a s t b
    · rw [half_first f]
      exact match_first h c.2.1 nb f
    · rw [half_second f]
      exact match_second h g c nb f
  by_cases hb : b = i
  · subst hb
    rw [half_old ha]
    apply match_swap
    by_cases f : Fst P b s t a
    · rw [half_first f]
      exact match_first h c.1 ha f
    · rw [half_second f]
      exact match_second h g (crosses_symm c) ha f
  · rw [half_old ha,half_old hb]
    exact match_old h c.1 ha c.2.1 hb

theorem half_len (h : Cut P Q i s t) {a : Nat} (ha : a < P.length) (b : Nat) :
    half P i s t a b < Q.length := by
  have l := h.len
  have site := h.site
  by_cases e : a = i
  · rw [e]
    rcases half_at (P := P) (i := i) (s := s) (t := t) b with k | k
    · rw [k]
      omega
    · rw [k]
      omega
  · rw [half_old e]
    exact moved_len h ha

theorem half_inj {a b c e : Nat} (k : half P i s t a b = half P i s t c e) : a = c := by
  by_cases ha : a = i
  · by_cases hc : c = i
    · rw [ha,hc]
    · exfalso
      rw [ha,half_old hc] at k
      have m := moved_ne hc
      rcases half_at (P := P) (i := i) (s := s) (t := t) b with u | u
      · exact m.1 (k.symm.trans u)
      · exact m.2 (k.symm.trans u)
  · by_cases hc : c = i
    · exfalso
      rw [hc,half_old ha] at k
      have m := moved_ne ha
      rcases half_at (P := P) (i := i) (s := s) (t := t) e with u | u
      · exact m.1 (k.trans u)
      · exact m.2 (k.trans u)
    · rw [half_old ha,half_old hc] at k
      exact moved_inj k

/-! ## 4. Every crossing of Q comes from one of P -/

theorem where_edge (h : Cut P Q i s t) {x : Nat} (hx : x < Q.length) :
    x = i ∨ x = i+1 ∨ ∃ a, a < P.length ∧ a ≠ i ∧ x = moved i a := by
  have l := h.len
  have site := h.site
  by_cases e : x = i
  · exact Or.inl e
  by_cases e1 : x = i+1
  · exact Or.inr (Or.inl e1)
  by_cases k : x < i
  · refine Or.inr (Or.inr ⟨x,by omega,e,?_⟩)
    unfold moved
    rw [ite_eq_left k]
  · refine Or.inr (Or.inr ⟨x-1,by omega,by omega,?_⟩)
    unfold moved
    rw [ite_eq_right (show ¬x-1 < i by omega)]
    omega

theorem back_first (h : Cut P Q i s t) {j : Nat} (hj : j < P.length) (nj : j ≠ i)
    (c : Crosses Q i (moved i j)) : Crosses P i j ∧ Fst P i s t j := by
  have site := h.site
  obtain ⟨hs,ht,n2,n3⟩ := facts h
  obtain ⟨x1,x2,y1,y2⟩ := new_first h hj nj
  have p := ((crosses_pat Q _ _).mp c).2.2
  unfold Pat at p
  rw [x1,x2,y1,y2] at p
  have a1 := pos_scale n2 ((t : Int)*d1 P i j)
  have a2 := pos_scale n2 ((t : Int)*d2 P i j)
  have b1 := pos_scale ht (d1 P i j)
  have b2 := pos_scale ht (d2 P i j)
  have a3 := pos_scale n3 (d1 P j i)
  have a4 := pos_scale n2 (tip P i s t j)
  have b3 := pos_scale hs (d1 P j i)
  have b4 := pos_scale ht (d2 P j i)
  have e : tip P i s t j = (s : Int)*d1 P j i+(t : Int)*d2 P j i := rfl
  rw [crosses_pat]
  rcases p with ⟨p1,p2,p3,p4⟩ | ⟨p1,p2,p3,p4⟩
  · have q1 := b1.2.mp (a1.2.mp p1)
    have q2 := b2.1.mp (a2.1.mp p2)
    have q3 := a3.1.mp p3
    have q4 := a4.2.mp p4
    have r3 := b3.1.mpr q3
    have q5 : d2 P j i < 0 := b4.2.mp (by omega)
    exact ⟨⟨by omega,hj,Or.inl ⟨q1,q2,q3,q5⟩⟩,Or.inr ⟨q4,q5⟩⟩
  · have q1 := a3.2.mp p1
    have q2 := a4.1.mp p2
    have q3 := b1.1.mp (a1.1.mp p3)
    have q4 := b2.2.mp (a2.2.mp p4)
    have r3 := b3.2.mpr q1
    have q5 : 0 < d2 P j i := b4.1.mp (by omega)
    exact ⟨⟨by omega,hj,Or.inr ⟨q1,q5,q3,q4⟩⟩,Or.inl ⟨q2,q5⟩⟩

theorem back_second (h : Cut P Q i s t) {j : Nat} (hj : j < P.length) (nj : j ≠ i)
    (c : Crosses Q (i+1) (moved i j)) : Crosses P i j ∧ ¬Fst P i s t j := by
  have site := h.site
  obtain ⟨hs,ht,n2,n3⟩ := facts h
  obtain ⟨x1,x2,y1,y2⟩ := new_second h hj nj
  have p := ((crosses_pat Q _ _).mp c).2.2
  unfold Pat at p
  rw [x1,x2,y1,y2] at p
  have a1 := pos_scale n2 ((s : Int)*d1 P i j)
  have a2 := pos_scale n2 ((s : Int)*d2 P i j)
  have b1 := pos_scale hs (d1 P i j)
  have b2 := pos_scale hs (d2 P i j)
  have a3 := pos_scale n2 (tip P i s t j)
  have a4 := pos_scale n3 (d2 P j i)
  have b3 := pos_scale hs (d1 P j i)
  have b4 := pos_scale ht (d2 P j i)
  have e : tip P i s t j = (s : Int)*d1 P j i+(t : Int)*d2 P j i := rfl
  rw [crosses_pat]
  rcases p with ⟨p1,p2,p3,p4⟩ | ⟨p1,p2,p3,p4⟩
  · have q1 := b1.2.mp (a1.2.mp p1)
    have q2 := b2.1.mp (a2.1.mp p2)
    have q3 := a3.1.mp p3
    have q4 := a4.2.mp p4
    have r4 := b4.2.mpr q4
    have q5 : 0 < d1 P j i := b3.1.mp (by omega)
    refine ⟨⟨by omega,hj,Or.inl ⟨q1,q2,q5,q4⟩⟩,?_⟩
    intro f
    unfold Fst at f
    omega
  · have q1 := a3.2.mp p1
    have q2 := a4.1.mp p2
    have q3 := b1.1.mp (a1.1.mp p3)
    have q4 := b2.2.mp (a2.2.mp p4)
    have r4 := b4.1.mpr q2
    have q5 : d1 P j i < 0 := b3.2.mp (by omega)
    refine ⟨⟨by omega,hj,Or.inr ⟨q5,q2,q3,q4⟩⟩,?_⟩
    intro f
    unfold Fst at f
    omega

theorem back_old (h : Cut P Q i s t) {a b : Nat} (ha : a < P.length) (na : a ≠ i)
    (hb : b < P.length) (nb : b ≠ i) (c : Crosses Q (moved i a) (moved i b)) :
    Crosses P a b := by
  obtain ⟨_,_,_,n3⟩ := facts h
  obtain ⟨x1,x2⟩ := old_old h ha na hb nb
  obtain ⟨y1,y2⟩ := old_old h hb nb ha na
  have p := ((crosses_pat Q _ _).mp c).2.2
  unfold Pat at p
  rw [x1,x2,y1,y2] at p
  rw [crosses_pat]
  refine ⟨ha,hb,?_⟩
  rcases p with ⟨p1,p2,p3,p4⟩ | ⟨p1,p2,p3,p4⟩
  · exact Or.inl ⟨(pos_scale n3 _).2.mp p1,(pos_scale n3 _).1.mp p2,
      (pos_scale n3 _).1.mp p3,(pos_scale n3 _).2.mp p4⟩
  · exact Or.inr ⟨(pos_scale n3 _).2.mp p1,(pos_scale n3 _).1.mp p2,
      (pos_scale n3 _).1.mp p3,(pos_scale n3 _).2.mp p4⟩

theorem half_onto (h : Cut P Q i s t) {x y : Nat} (c : Crosses Q x y) :
    ∃ a b, Crosses P a b ∧ half P i s t a b = x ∧ half P i s t b a = y := by
  -- one visit on the cut edge, the other on an old edge
  have one : ∀ {z j : Nat}, (z = i ∨ z = i+1) → j < P.length → j ≠ i →
      Crosses Q z (moved i j) → Crosses P i j ∧ half P i s t i j = z := by
    intro z j hz hj nj cz
    rcases hz with hz | hz
    · rw [hz] at cz
      obtain ⟨cp,f⟩ := back_first h hj nj cz
      exact ⟨cp,(half_first f).trans hz.symm⟩
    · rw [hz] at cz
      obtain ⟨cp,f⟩ := back_second h hj nj cz
      exact ⟨cp,(half_second f).trans hz.symm⟩
  have both : ∀ {z w : Nat}, (z = i ∨ z = i+1) → (w = i ∨ w = i+1) → ¬Crosses Q z w := by
    intro z w hz hw cz
    rcases hz with hz | hz <;> rcases hw with hw | hw <;> rw [hz,hw] at cz
    · exact self_free cz
    · exact not_next Q i cz
    · exact not_next Q i (crosses_symm cz)
    · exact self_free cz
  have old' : ∀ {z : Nat}, z < Q.length → (z = i ∨ z = i+1) ∨
      ∃ a, a < P.length ∧ a ≠ i ∧ z = moved i a := by
    intro z hz
    rcases where_edge h hz with e | e | e
    · exact Or.inl (Or.inl e)
    · exact Or.inl (Or.inr e)
    · exact Or.inr e
  rcases old' c.1 with hx | ⟨a,ha,na,ea⟩
  · rcases old' c.2.1 with hy | ⟨b,hb,nb,eb⟩
    · exact absurd c (both hx hy)
    · rw [eb] at c
      obtain ⟨cp,e⟩ := one hx hb nb c
      exact ⟨i,b,cp,e,(half_old nb).trans eb.symm⟩
  · rcases old' c.2.1 with hy | ⟨b,hb,nb,eb⟩
    · rw [ea] at c
      obtain ⟨cp,e⟩ := one hy ha na (crosses_symm c)
      exact ⟨a,i,crosses_symm cp,(half_old na).trans ea.symm,e⟩
    · rw [ea,eb] at c
      exact ⟨a,b,back_old h ha na hb nb c,(half_old na).trans ea.symm,
        (half_old nb).trans eb.symm⟩

theorem cut_twin (h : Cut P Q i s t) (g : Generic Q) : Twin P Q (half P i s t) := by
  refine twin_of ?_ ?_ ?_ ?_
  · intro a b c
    exact half_len h c.1 b
  · intro a b c
    exact half_match h g c
  · intro a b c e _ _ x y
    exact ⟨half_inj x,half_inj y⟩
  · intro x y c
    exact half_onto h c

/-! ## 5. The order along the trip -/

theorem half_mono {a c : Nat} (lt : a < c) (b e : Nat) :
    half P i s t a b < half P i s t c e := by
  by_cases ha : a = i
  · have hc : c ≠ i := by omega
    rw [half_old hc,ha]
    have m : moved i c = c+1 := by
      unfold moved
      rw [ite_eq_right (show ¬c < i by omega)]
    rw [m]
    rcases half_at (P := P) (i := i) (s := s) (t := t) b with k | k
    · rw [k]
      omega
    · rw [k]
      omega
  · rw [half_old ha]
    by_cases hc : c = i
    · have m : moved i a = a := by
        unfold moved
        rw [ite_eq_left (show a < i by omega)]
      rw [m,hc]
      rcases half_at (P := P) (i := i) (s := s) (t := t) e with k | k
      · rw [k]
        omega
      · rw [k]
        omega
    · rw [half_old hc]
      exact (moved_mono i a c).mpr lt

/-- Seen from an old edge a, both values of edge b change by one factor. -/
theorem edge_factor (h : Cut P Q i s t) {a b : Nat} (ha : a < P.length) (na : a ≠ i)
    (hb : b < P.length) : ∃ k : Int, 0 < k ∧
      d1 Q (half P i s t b a) (moved i a) = k*d1 P b a ∧
      d2 Q (half P i s t b a) (moved i a) = k*d2 P b a := by
  obtain ⟨hs,ht,n2,n3⟩ := facts h
  by_cases e : b = i
  · rw [e]
    by_cases f : Fst P i s t a
    · obtain ⟨x1,x2,_,_⟩ := new_first h ha na
      rw [half_first f,x1,x2]
      exact ⟨_,Int.mul_pos n2 ht,(Int.mul_assoc _ _ _).symm,(Int.mul_assoc _ _ _).symm⟩
    · obtain ⟨x1,x2,_,_⟩ := new_second h ha na
      rw [half_second f,x1,x2]
      exact ⟨_,Int.mul_pos n2 hs,(Int.mul_assoc _ _ _).symm,(Int.mul_assoc _ _ _).symm⟩
  · obtain ⟨x1,x2⟩ := old_old h hb e ha na
    rw [half_old e]
    exact ⟨_,n3,x1,x2⟩

theorem lead_old (h : Cut P Q i s t) {a b e : Nat} (ha : a < P.length) (na : a ≠ i)
    (hb : b < P.length) (he : e < P.length) : ∃ k : Int, 0 < k ∧
      lead Q (moved i a) (half P i s t b a) (half P i s t e a) = k*lead P a b e := by
  obtain ⟨k,pk,x1,x2⟩ := edge_factor h ha na hb
  obtain ⟨l,pl,y1,y2⟩ := edge_factor h ha na he
  refine ⟨k*l,Int.mul_pos pk pl,?_⟩
  unfold lead
  rw [x1,x2,y1,y2]
  grind

/-- t times lead is X Z' - Y Z. -/
theorem lead_tip (P : Knot) (i s t b e : Nat) : (t : Int)*lead P i b e =
    d1 P b i*tip P i s t e - d1 P e i*tip P i s t b := by
  unfold lead tip
  grind

theorem lead_both_first (h : Cut P Q i s t) {b e : Nat} (hb : b < P.length) (nb : b ≠ i)
    (he : e < P.length) (ne : e ≠ i) : ∃ k : Int, 0 < k ∧
      lead Q i (moved i b) (moved i e) = k*lead P i b e := by
  obtain ⟨hs,ht,n2,n3⟩ := facts h
  obtain ⟨_,_,x1,x2⟩ := new_first h hb nb
  obtain ⟨_,_,y1,y2⟩ := new_first h he ne
  refine ⟨_,Int.mul_pos (Int.mul_pos n3 n2) ht,?_⟩
  have l := lead_tip P i s t b e
  rw [Int.mul_assoc,l]
  unfold lead
  rw [x1,x2,y1,y2]
  generalize ((s : Int)+(t : Int)) = n
  grind

theorem lead_both_second (h : Cut P Q i s t) {b e : Nat} (hb : b < P.length) (nb : b ≠ i)
    (he : e < P.length) (ne : e ≠ i) : ∃ k : Int, 0 < k ∧
      lead Q (i+1) (moved i b) (moved i e) = k*lead P i b e := by
  obtain ⟨hs,ht,n2,n3⟩ := facts h
  obtain ⟨_,_,x1,x2⟩ := new_second h hb nb
  obtain ⟨_,_,y1,y2⟩ := new_second h he ne
  refine ⟨_,Int.mul_pos (Int.mul_pos n2 n3) hs,?_⟩
  unfold lead
  rw [x1,x2,y1,y2]
  unfold tip
  generalize ((s : Int)+(t : Int)) = n
  grind

/-- A crossing on the second half is not before one on the first half. -/
theorem not_before (h : Cut P Q i s t) (g : Generic Q) {b e : Nat} (cb : Crosses P i b)
    (ce : Crosses P i e) (nb : b ≠ i) (fb : ¬Fst P i s t b) (fe : Fst P i s t e) :
    ¬Earlier P i b e := by
  intro early
  unfold Fst at fb fe
  obtain ⟨hs,ht,_,_⟩ := facts h
  have z := tip_ne h g cb nb
  have l := lead_tip P i s t b e
  have sc := pos_scale ht (lead P i b e)
  obtain ⟨o1,o2,o3,o4⟩ := early_lead cb ce
  rcases ((crosses_pat P i b).mp cb).2.2 with p | p <;>
    rcases ((crosses_pat P i e).mp ce).2.2 with q | q
  · have r := sc.1.mpr ((o1 p q).mp early)
    obtain ⟨_,_,p3,p4⟩ := p
    obtain ⟨_,_,q3,q4⟩ := q
    have u := Int.mul_neg_of_pos_of_neg p3 (show tip P i s t e < 0 by omega)
    have v := Int.mul_pos q3 (show 0 < tip P i s t b by omega)
    omega
  · have r := sc.2.mpr ((o3 p q).mp early)
    obtain ⟨_,_,p3,p4⟩ := p
    obtain ⟨q1,q2,_,_⟩ := q
    have u := Int.mul_pos p3 (show 0 < tip P i s t e by omega)
    have v := Int.mul_neg_of_neg_of_pos q1 (show 0 < tip P i s t b by omega)
    omega
  · have r := sc.2.mpr ((o4 p q).mp early)
    obtain ⟨p1,p2,_,_⟩ := p
    obtain ⟨_,_,q3,q4⟩ := q
    have u := Int.mul_pos_of_neg_of_neg p1 (show tip P i s t e < 0 by omega)
    have v := Int.mul_neg_of_pos_of_neg q3 (show tip P i s t b < 0 by omega)
    omega
  · have r := sc.1.mpr ((o2 p q).mp early)
    obtain ⟨p1,p2,_,_⟩ := p
    obtain ⟨q1,q2,_,_⟩ := q
    have u := Int.mul_neg_of_neg_of_pos p1 (show 0 < tip P i s t e by omega)
    have v := Int.mul_pos_of_neg_of_neg q1 (show tip P i s t b < 0 by omega)
    omega

/-- Equal edges in Q and one positive factor: the order is carried over. -/
theorem factor_early (h : Cut P Q i s t) (g : Generic Q) {a b e : Nat}
    (cb : Crosses P a b) (ce : Crosses P a e)
    (same : half P i s t a b = half P i s t a e)
    (f : ∃ k : Int, 0 < k ∧ lead Q (half P i s t a b) (half P i s t b a)
      (half P i s t e a) = k*lead P a b e) (early : Earlier P a b e) :
    Earlier Q (half P i s t a b) (half P i s t b a) (half P i s t e a) := by
  have w := cut_twin h g
  have mb := half_match h g cb
  have me := half_match h g ce
  have ce' := w.up a e ce
  rw [← same] at ce' me
  obtain ⟨k,pk,x⟩ := f
  refine early_carry cb ce (w.up a b cb) ce' mb.pat mb.tap me.pat me.tap ?_ ?_ early
  · intro y
    rw [x]
    exact (pos_scale pk _).1.mpr y
  · intro y
    rw [x]
    exact (pos_scale pk _).2.mpr y

theorem cut_before (h : Cut P Q i s t) (g : Generic Q) (x y : Nat × Nat)
    (cx : Crosses P x.1 x.2) (cy : Crosses P y.1 y.2) (b : Before P x y) :
    Before Q (visit (half P i s t) x) (visit (half P i s t) y) := by
  obtain ⟨a,b1⟩ := x
  obtain ⟨c,e1⟩ := y
  have cx : Crosses P a b1 := cx
  have cy : Crosses P c e1 := cy
  show half P i s t a b1 < half P i s t c e1 ∨ (half P i s t a b1 = half P i s t c e1 ∧
    Earlier Q (half P i s t a b1) (half P i s t b1 a) (half P i s t e1 c))
  rcases b with b | ⟨b,k⟩
  · exact Or.inl (half_mono b _ _)
  · have b : a = c := b
    have k : Earlier P a b1 e1 := k
    subst b
    by_cases ha : a = i
    · subst ha
      have nb := off_edge cx rfl
      have ne := off_edge cy rfl
      by_cases fb : Fst P a s t b1
      · by_cases fe : Fst P a s t e1
        · have same : half P a s t a b1 = half P a s t a e1 :=
            (half_first fb).trans (half_first fe).symm
          refine Or.inr ⟨same,factor_early h g cx cy same ?_ k⟩
          rw [half_first fb,half_old nb,half_old ne]
          exact lead_both_first h cx.2.1 nb cy.2.1 ne
        · refine Or.inl ?_
          rw [half_first fb,half_second fe]
          omega
      · by_cases fe : Fst P a s t e1
        · exact absurd k (not_before h g cx cy nb fb fe)
        · have same : half P a s t a b1 = half P a s t a e1 :=
            (half_second fb).trans (half_second fe).symm
          refine Or.inr ⟨same,factor_early h g cx cy same ?_ k⟩
          rw [half_second fb,half_old nb,half_old ne]
          exact lead_both_second h cx.2.1 nb cy.2.1 ne
    · have same : half P i s t a b1 = half P i s t a e1 :=
        (half_old ha).trans (half_old ha).symm
      refine Or.inr ⟨same,factor_early h g cx cy same ?_ k⟩
      rw [half_old ha]
      exact lead_old h cx.1 ha cx.2.1 cy.2.1

theorem cut_same {d e : Diagram} (gp : Generic P) (gq : Generic Q) (h : Cut P Q i s t)
    (r : Reads P d) (r' : Reads Q e) : Same d e :=
  twin_reads gp gq (cut_twin h gq) (cut_before h gq) r r'

end

/-! ## 6. Lists -/

section
variable {X Y : List V3} {c : V3} {i : Nat}

theorem put_low (lx : X.length = i+1) {k : Nat} (hk : k ≤ i) :
    vert (X ++ c :: Y) k = vert (X ++ Y) k := by
  have l1 : (X ++ c :: Y).length = X.length+(Y.length+1) := by
    rw [List.length_append,List.length_cons]
  have l2 : (X ++ Y).length = X.length+Y.length := List.length_append
  rw [vert_lt _ (show k < (X ++ c :: Y).length by omega),
    vert_lt _ (show k < (X ++ Y).length by omega),
    List.getElem?_append_left (show k < X.length by omega),
    List.getElem?_append_left (show k < X.length by omega)]

theorem put_mid (lx : X.length = i+1) : vert (X ++ c :: Y) (i+1) = c := by
  have l1 : (X ++ c :: Y).length = X.length+(Y.length+1) := by
    rw [List.length_append,List.length_cons]
  rw [vert_lt _ (show i+1 < (X ++ c :: Y).length by omega),
    List.getElem?_append_right (show X.length ≤ i+1 by omega),
    show i+1-X.length = 0 by omega] <;> rfl

theorem put_high (lx : X.length = i+1) {k : Nat} (lo : i < k) (hi : k ≤ (X ++ Y).length) :
    vert (X ++ c :: Y) (k+1) = vert (X ++ Y) k := by
  have l1 : (X ++ c :: Y).length = X.length+(Y.length+1) := by
    rw [List.length_append,List.length_cons]
  have l2 : (X ++ Y).length = X.length+Y.length := List.length_append
  by_cases h : k < (X ++ Y).length
  · rw [vert_lt _ (show k+1 < (X ++ c :: Y).length by omega),vert_lt _ h,
      List.getElem?_append_right (show X.length ≤ k+1 by omega),
      List.getElem?_append_right (show X.length ≤ k by omega),
      show k+1-X.length = (k-X.length)+1 by omega,List.getElem?_cons_succ]
  · have e1 : k+1 = (X ++ c :: Y).length := by omega
    have e2 : k = (X ++ Y).length := by omega
    have z := put_low (Y := Y) (c := c) lx (Nat.zero_le i)
    rw [e1,vert_wrap,z,e2,vert_wrap]

end

theorem split_cut (A B : Knot) (u v : V3) (s t : Nat) (hs : 0 < s) (ht : 0 < t) :
    Cut (A ++ u :: v :: B)
      (scaled (s+t) A ++ smul ((s+t : Nat) : Int) u :: mix s t u v ::
        smul ((s+t : Nat) : Int) v :: scaled (s+t) B) A.length s t := by
  have cast : ((s+t : Nat) : Int) = (s : Int)+(t : Int) := by omega
  obtain ⟨X,hX⟩ : ∃ X, X = scaled (s+t) A ++ [smul ((s+t : Nat) : Int) u] := ⟨_,rfl⟩
  obtain ⟨Y,hY⟩ : ∃ Y, Y = smul ((s+t : Nat) : Int) v :: scaled (s+t) B := ⟨_,rfl⟩
  have lx : X.length = A.length+1 := by
    rw [hX]
    simp [scaled]
  have old' : X ++ Y = scaled (s+t) (A ++ u :: v :: B) := by
    rw [hX,hY]
    simp [scaled]
  have new' : scaled (s+t) A ++ smul ((s+t : Nat) : Int) u :: mix s t u v ::
      smul ((s+t : Nat) : Int) v :: scaled (s+t) B = X ++ mix s t u v :: Y := by
    rw [hX,hY]
    simp
  have lp : (A ++ u :: v :: B).length = A.length+(B.length+2) := by
    rw [List.length_append,List.length_cons,List.length_cons]
  have lo : (X ++ Y).length = (A ++ u :: v :: B).length := by
    rw [old',length_scaled]
  have l1 : (X ++ mix s t u v :: Y).length = X.length+(Y.length+1) := by
    rw [List.length_append,List.length_cons]
  have l2 : (X ++ Y).length = X.length+Y.length := List.length_append
  have each : ∀ k, vert (X ++ Y) k =
      smul ((s : Int)+(t : Int)) (vert (A ++ u :: v :: B) k) := by
    intro k
    rw [old',vert_scaled,cast]
  have pu : vert (A ++ u :: v :: B) A.length = u := by
    rw [vert_lt _ (show A.length < (A ++ u :: v :: B).length by omega),
      List.getElem?_append_right (Nat.le_refl _),Nat.sub_self] <;> rfl
  have pv : vert (A ++ u :: v :: B) (A.length+1) = v := by
    rw [vert_lt _ (show A.length+1 < (A ++ u :: v :: B).length by omega),
      List.getElem?_append_right (show A.length ≤ A.length+1 by omega),
      Nat.add_sub_cancel_left] <;> rfl
  rw [new']
  refine ⟨hs,ht,by omega,by omega,?_,?_,?_⟩
  · intro k hk
    rw [put_low lx hk]
    exact each k
  · rw [put_mid lx,pu,pv]
    exact mix_line s t u v
  · intro k lo' hi
    have hi' : k ≤ (X ++ Y).length := by omega
    rw [put_high lx lo' hi']
    exact each k

/-! ## 7. The obligation -/

theorem free_same : FreeSame := by
  intro P Q d gp gq f r
  obtain ⟨e,r'⟩ := reading_exists Q gq
  refine ⟨e,r',?_⟩
  cases f with
  | turn A B => exact turn_same gp gq r r'
  | size m P pos => exact size_same pos gp gq r r'
  | split A B u v s t hs ht => exact cut_same gp gq (split_cut A B u v s t hs ht) r r'
  | slide A B u v clear => exact slide_same gp gq clear r r'

#print axioms cut_same
#print axioms free_same
end KT84.Actual
