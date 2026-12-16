import KT84Check_K76

/- KT03 R15 K77b. In an empty triangle the visits of I and II are
   neighbours. First half of OneDown and TwoDown: no word appears here,
   only the order of crossings along the edges of the polygon. -/
namespace KT84.Actual
set_option maxHeartbeats 4000000

theorem vert_lt (P : Knot) {k : Nat} (h : k < P.length) :
    vert P k = P[k]?.getD ⟨0,0,0⟩ := by
  unfold vert
  rw [Nat.mod_eq_of_lt h]

theorem vert_wrap (P : Knot) : vert P P.length = vert P 0 := by
  unfold vert
  rw [Nat.mod_self,Nat.zero_mod]

theorem bend_len {P Q : Knot} {i : Nat} {c : V3} (b : Bend P Q i c) :
    Q.length = P.length+1 := by
  have s := b.site
  rw [b.same]
  simp only [List.length_append,List.length_cons,List.length_take,List.length_drop]
  omega

theorem bend_low {P Q : Knot} {i : Nat} {c : V3} (b : Bend P Q i c) {k : Nat}
    (h : k ≤ i) : vert Q k = vert P k := by
  have s := b.site
  have l := bend_len b
  rw [vert_lt Q (by omega),vert_lt P (by omega),b.same,
    List.getElem?_append_left (by rw [List.length_take]; omega),
    List.getElem?_take_of_lt (by omega)]

theorem bend_mid {P Q : Knot} {i : Nat} {c : V3} (b : Bend P Q i c) :
    vert Q (i+1) = c := by
  have s := b.site
  have l := bend_len b
  have t : (P.take (i+1)).length = i+1 := by
    rw [List.length_take]
    omega
  rw [vert_lt Q (by omega),b.same,List.getElem?_append_right (by omega),t,Nat.sub_self]
  all_goals rfl

theorem bend_high {P Q : Knot} {i : Nat} {c : V3} (b : Bend P Q i c) {k : Nat}
    (lo : i < k) (hi : k < P.length) : vert Q (k+1) = vert P k := by
  have s := b.site
  have l := bend_len b
  have t : (P.take (i+1)).length = i+1 := by
    rw [List.length_take]
    omega
  rw [vert_lt Q (by omega),vert_lt P hi,b.same,List.getElem?_append_right (by omega),t,
    show k+1-(i+1) = (k-(i+1))+1 by omega,List.getElem?_cons_succ,List.getElem?_drop,
    show i+1+(k-(i+1)) = k by omega]

theorem bend_end {P Q : Knot} {i : Nat} {c : V3} (b : Bend P Q i c) :
    vert Q (P.length+1) = vert P P.length := by
  rw [← bend_len b,vert_wrap Q,vert_wrap P]
  exact bend_low b (Nat.zero_le i)

/-- An old edge keeps both ends. -/
theorem edge_moved {P Q : Knot} {i : Nat} {c : V3} (b : Bend P Q i c) {j : Nat}
    (hj : j < P.length) (ne : j ≠ i) :
    vert Q (moved i j) = vert P j ∧ vert Q (moved i j+1) = vert P (j+1) := by
  unfold moved
  by_cases h : j < i
  · rw [ite_eq_left h]
    exact ⟨bend_low b (by omega),bend_low b (by omega)⟩
  · rw [ite_eq_right h]
    refine ⟨bend_high b (by omega) hj,?_⟩
    by_cases last : j+1 = P.length
    · rw [last]
      exact bend_end b
    · exact bend_high b (by omega) (by omega)

theorem old_edge {P Q : Knot} {i k : Nat} {c : V3} (b : Bend P Q i c)
    (hk : k < Q.length) (n1 : k ≠ i) (n2 : k ≠ i+1) :
    ∃ j, j < P.length ∧ j ≠ i ∧ k = moved i j := by
  have l := bend_len b
  have s := b.site
  by_cases h : k < i
  · exact ⟨k,by omega,n1,by rw [moved,ite_eq_left h]⟩
  · refine ⟨k-1,by omega,by omega,?_⟩
    rw [moved,ite_eq_right (by omega)]
    omega

theorem not_self (P : Knot) (i : Nat) : ¬Crosses P i i := by
  intro h
  have z : d1 P i i = 0 := det_back _ _
  exact (signs_nonzero ((crosses_sg P i i).mp h).2.2).1 z

theorem not_next (P : Knot) (i : Nat) : ¬Crosses P i (i+1) := by
  intro h
  have z : d1 P i (i+1) = 0 := det_last _ _
  exact (signs_nonzero ((crosses_sg P i (i+1)).mp h).2.2).1 z

theorem tri_left (x y : Nat) (a c b : V3) : tri x y 0 a c b = mix x y a c := by
  simp [tri,mix,plus,smul]

theorem tri_right (x y : Nat) (a c b : V3) : tri 0 x y a c b = mix x y c b := by
  simp [tri,mix,plus,smul]

theorem tri_start (a c b : V3) : tri 1 0 0 a c b = a := by
  cases a
  simp [tri,mix,plus,smul]

theorem mix_end (a b : V3) : mix 0 1 a b = b := by
  cases b
  simp [mix,plus,smul]

/-- An edge of Q with a point of the triangle off the line a b comes
    from an edge that touches the triangle. -/
theorem touched {P Q : Knot} {i k u v r s t : Nat} {c : V3} (b : Bend P Q i c)
    (hk : k < Q.length) (n1 : k ≠ i) (n2 : k ≠ i+1) (pos : 0 < u+v) (hs : 0 < s)
    (e : mix u v (vert Q k) (vert Q (k+1)) = tri r s t (vert P i) c (vert P (i+1))) :
    ∃ j, k = moved i j ∧ Touch P i c j := by
  obtain ⟨j,hj,ne,eq⟩ := old_edge b hk n1 n2
  obtain ⟨p,q⟩ := edge_moved b hj ne
  rw [eq,p,q] at e
  exact ⟨j,eq,hj,ne,u,v,r,s,t,pos,e,fun z => by omega⟩

/-- A crossing on a c, as a point of the triangle. -/
theorem on_left {P Q : Knot} {i k x y u v : Nat} {c : V3} (b : Bend P Q i c)
    (h : Hit Q i k x y u v) :
    mix u v (vert Q k) (vert Q (k+1)) = tri x y 0 (vert P i) c (vert P (i+1)) := by
  unfold Hit at h
  rw [bend_low b (Nat.le_refl i),bend_mid b] at h
  rw [tri_left]
  exact h.symm

/-- A crossing on c b, as a point of the triangle. -/
theorem on_right {P Q : Knot} {i k x y u v : Nat} {c : V3} (b : Bend P Q i c)
    (h : Hit Q (i+1) k x y u v) :
    mix u v (vert Q k) (vert Q (k+1)) = tri 0 x y (vert P i) c (vert P (i+1)) := by
  unfold Hit at h
  rw [bend_mid b,bend_high b (Nat.lt_succ_self i) b.site] at h
  rw [tri_right]
  exact h.symm

theorem touch_left {P Q : Knot} {i k : Nat} {c : V3} (b : Bend P Q i c)
    (cr : Crosses Q i k) : ∃ j, k = moved i j ∧ Touch P i c j := by
  have n1 : k ≠ i := by
    intro z
    rw [z] at cr
    exact not_self Q i cr
  have n2 : k ≠ i+1 := by
    intro z
    rw [z] at cr
    exact not_next Q i cr
  obtain ⟨_,hk,⟨x,y,u,v,px,py,pu,pv,h⟩,_⟩ := cr
  exact touched b hk n1 n2 (by omega) py (on_left b h)

theorem touch_right {P Q : Knot} {i k : Nat} {c : V3} (b : Bend P Q i c)
    (cr : Crosses Q (i+1) k) : ∃ j, k = moved i j ∧ Touch P i c j := by
  have n1 : k ≠ i+1 := by
    intro z
    rw [z] at cr
    exact not_self Q (i+1) cr
  have n2 : k ≠ i := by
    intro z
    rw [z] at cr
    exact not_next Q i (crosses_symm cr)
  obtain ⟨_,hk,⟨x,y,u,v,px,py,pu,pv,h⟩,_⟩ := cr
  exact touched b hk n2 n1 (by omega) px (on_right b h)

/-! ## Convexity along one edge -/

theorem amid_int {U V a c b A B x y r s t x' y' r' s' t' X Y u v m n D : Int}
    (p : x*U+y*V = r*a+s*c+t*b) (p' : x'*U+y'*V = r'*a+s'*c+t'*b)
    (q : X*U+Y*V = u*A+v*B) (h1 : m*x+n*x' = D*X) (h2 : m*y+n*y' = D*Y) :
    (D*u)*A+(D*v)*B = (m*r+n*r')*a+(m*s+n*s')*c+(m*t+n*t')*b := by
  have e1 : (D*u)*A+(D*v)*B = D*(u*A+v*B) := by grind
  have e2 : D*(X*U+Y*V) = (D*X)*U+(D*Y)*V := by grind
  have e3 : (m*x+n*x')*U+(m*y+n*y')*V = m*(x*U+y*V)+n*(x'*U+y'*V) := by grind
  have e4 : m*(r*a+s*c+t*b)+n*(r'*a+s'*c+t'*b) =
      (m*r+n*r')*a+(m*s+n*s')*c+(m*t+n*t')*b := by grind
  rw [e1,← q,e2,← h1,← h2,e3,p,p',e4]

/-- A point of an edge between two points of the triangle is in it. -/
theorem amid {U V a c b A B : V3} {x y r s t x' y' r' s' t' X Y u v m n D : Nat}
    (p : mix x y U V = tri r s t a c b) (p' : mix x' y' U V = tri r' s' t' a c b)
    (q : mix X Y U V = mix u v A B) (h1 : m*x+n*x' = D*X) (h2 : m*y+n*y' = D*Y) :
    mix (D*u) (D*v) A B = tri (m*r+n*r') (m*s+n*s') (m*t+n*t') a c b := by
  have k1 : (m : Int)*(x : Int)+(n : Int)*(x' : Int) = (D : Int)*(X : Int) := by
    exact_mod_cast h1
  have k2 : (m : Int)*(y : Int)+(n : Int)*(y' : Int) = (D : Int)*(Y : Int) := by
    exact_mod_cast h2
  simp only [mix,tri,plus,smul,V3.mk.injEq] at p p' q ⊢
  obtain ⟨p1,p2,p3⟩ := p
  obtain ⟨r1,r2,r3⟩ := p'
  obtain ⟨q1,q2,q3⟩ := q
  simp only [Int.natCast_add,Int.natCast_mul]
  exact ⟨amid_int p1 r1 q1 k1 k2,amid_int p2 r2 q2 k1 k2,amid_int p3 r3 q3 k1 k2⟩

theorem wedge {x y x' y' X Y : Nat} (hx : 0 < x) (hX : 0 < X)
    (l : X*y < x*Y) (r : x'*Y < X*y') :
    ∃ m n D, 0 < m ∧ 0 < n ∧ 0 < D ∧ m*x+n*x' = D*X ∧ m*y+n*y' = D*Y := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt l)
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt r)
  have pm : 0 < m := by omega
  have pn : 0 < n := by omega
  have in' : (x : Int)*(Y : Int) = (X : Int)*(y : Int)+(n : Int) := by exact_mod_cast hn
  have im : (X : Int)*(y' : Int) = (x' : Int)*(Y : Int)+(m : Int) := by exact_mod_cast hm
  have k : (X : Int)*((x : Int)*(y' : Int)-(x' : Int)*(y : Int)) =
      (m : Int)*(x : Int)+(n : Int)*(x' : Int) := by
    have a1 : (X : Int)*((x : Int)*(y' : Int)-(x' : Int)*(y : Int)) =
        (x : Int)*((X : Int)*(y' : Int))-(x' : Int)*((X : Int)*(y : Int)) := by grind
    have a2 : (X : Int)*(y : Int) = (x : Int)*(Y : Int)-(n : Int) := by omega
    rw [a1,im,a2]
    grind
  have j : (Y : Int)*((x : Int)*(y' : Int)-(x' : Int)*(y : Int)) =
      (m : Int)*(y : Int)+(n : Int)*(y' : Int) := by
    have a1 : (Y : Int)*((x : Int)*(y' : Int)-(x' : Int)*(y : Int)) =
        (y' : Int)*((x : Int)*(Y : Int))-(y : Int)*((x' : Int)*(Y : Int)) := by grind
    have a2 : (x' : Int)*(Y : Int) = (X : Int)*(y' : Int)-(m : Int) := by omega
    rw [a1,in',a2]
    grind
  have lt : 0 < (x : Int)*(y' : Int)-(x' : Int)*(y : Int) := by
    apply Int.not_le.mp
    intro le
    have p1 := Int.mul_nonneg (show (0 : Int) ≤ (X : Int) by omega)
      (show 0 ≤ -((x : Int)*(y' : Int)-(x' : Int)*(y : Int)) by omega)
    rw [Int.mul_neg] at p1
    have p2 := Int.mul_pos (show (0 : Int) < (m : Int) by omega)
      (show (0 : Int) < (x : Int) by omega)
    have p3 := Int.mul_nonneg (show (0 : Int) ≤ (n : Int) by omega)
      (show (0 : Int) ≤ (x' : Int) by omega)
    omega
  obtain ⟨D,hD⟩ := Int.eq_ofNat_of_zero_le (Int.le_of_lt lt)
  rw [hD] at k j lt
  refine ⟨m,n,D,pm,pn,by omega,?_,?_⟩
  · have k' : (m : Int)*(x : Int)+(n : Int)*(x' : Int) = (D : Int)*(X : Int) := by
      rw [← k,Int.mul_comm]
    exact_mod_cast k'
  · have j' : (m : Int)*(y : Int)+(n : Int)*(y' : Int) = (D : Int)*(Y : Int) := by
      rw [← j,Int.mul_comm]
    exact_mod_cast j'

/-- No edge of Q other than the two new ones meets edge g of Q strictly
    between two of its points in the triangle, unless it touches. -/
theorem amid_touch {P Q : Knot} {i g k x y r s t x' y' r' s' t' X Y u v : Nat} {c : V3}
    (b : Bend P Q i c) (hk : k < Q.length) (n1 : k ≠ i) (n2 : k ≠ i+1)
    (p : mix x y (vert Q g) (vert Q (g+1)) = tri r s t (vert P i) c (vert P (i+1)))
    (p' : mix x' y' (vert Q g) (vert Q (g+1)) = tri r' s' t' (vert P i) c (vert P (i+1)))
    (q : Hit Q g k X Y u v) (hx : 0 < x) (hX : 0 < X) (pos : 0 < u+v)
    (hs : 0 < s ∨ 0 < s') (l : X*y < x*Y) (w : x'*Y < X*y') :
    ∃ j, k = moved i j ∧ Touch P i c j := by
  obtain ⟨m,n,D,hm,hn,hD,h1,h2⟩ := wedge hx hX l w
  have e := amid p p' q h1 h2
  refine touched b hk n1 n2 (u := D*u) (v := D*v) ?_ ?_ e
  · rw [← Nat.mul_add]
    exact Nat.mul_pos hD pos
  · rcases hs with hs | hs
    · have := Nat.mul_pos hm hs
      omega
    · have := Nat.mul_pos hn hs
      omega

/-! ## The neighbours -/

/-- I: no visit on a c, one visit on c b, and after that crossing the
    preceding edge has no further visit. -/
theorem one_quiet {P Q : Knot} {i e : Nat} {c : V3} (gq : Generic Q) (b : Bend P Q i c)
    (he : e < P.length) (pre : (e+1)%P.length = i) (only : ∀ j, Touch P i c j ↔ j = e)
    (cr : Crosses Q (i+1) (moved i e)) :
    (∀ k, ¬Crosses Q i k) ∧ (∀ k, Crosses Q (i+1) k ↔ k = moved i e) ∧
    (∀ k, Crosses Q (moved i e) k → k ≠ i+1 → Earlier Q (moved i e) k (i+1)) := by
  have ne : e ≠ i := by
    have z := (only e).mpr rfl
    exact z.2.1
  have tail : vert Q (moved i e+1) = vert P i := by
    rw [(edge_moved b he ne).2,← vert_mod P (e+1),pre]
  have none : ∀ k, ¬Crosses Q i k := by
    intro k h
    obtain ⟨j,eq,t⟩ := touch_left b h
    rw [(only j).mp t] at eq
    rw [eq] at h
    have z : d2 Q i (moved i e) = 0 := by
      unfold d2
      rw [tail,← bend_low b (Nat.le_refl i)]
      exact det_back _ _
    exact (signs_nonzero ((crosses_sg Q i (moved i e)).mp h).2.2).2.1 z
  refine ⟨none,?_,?_⟩
  · intro k
    constructor
    · intro h
      obtain ⟨j,eq,t⟩ := touch_right b h
      rw [(only j).mp t] at eq
      exact eq
    · intro h
      rw [h]
      exact cr
  · intro k ck nk
    have back := crosses_symm cr
    obtain ⟨_,_,⟨s,t,x,y,ps,pt,px,py,h⟩,_⟩ := id cr
    obtain ⟨_,hk,⟨X,Y,u,v,pX,pY,pu,pv,q⟩,_⟩ := id ck
    have h' : Hit Q (moved i e) (i+1) x y s t := Eq.symm h
    have diff := gq.double (moved i e) (i+1) k x y s t X Y u v back ck (Ne.symm nk)
      (by omega) (by omega) h' q
    by_cases lt : Y*x < y*X
    · exact ⟨X,Y,u,v,x,y,s,t,by omega,by omega,q,h',lt⟩
    exfalso
    have l : X*y < x*Y := by
      rw [Nat.mul_comm X y,Nat.mul_comm x Y]
      rw [Nat.mul_comm x Y,Nat.mul_comm X y] at diff
      omega
    have p := on_right b h
    have p' : mix 0 1 (vert Q (moved i e)) (vert Q (moved i e+1)) =
        tri 1 0 0 (vert P i) c (vert P (i+1)) := by
      rw [tri_start,tail]
      exact mix_end _ _
    have n1 : k ≠ i := by
      intro z
      rw [z] at ck
      exact none _ (crosses_symm ck)
    obtain ⟨j,eq,tj⟩ := amid_touch b hk n1 nk p p' q px pX (by omega) (Or.inl ps) l
      (by omega)
    rw [(only j).mp tj] at eq
    rw [eq] at ck
    exact not_self Q _ ck

/-- II: one visit on each new edge, and no visit of the foreign strand
    between its two. -/
theorem two_quiet {P Q : Knot} {i e : Nat} {c : V3} (gq : Generic Q) (b : Bend P Q i c)
    (only : ∀ j, Touch P i c j ↔ j = e)
    (cl : Crosses Q i (moved i e)) (cr : Crosses Q (i+1) (moved i e)) :
    (∀ k, Crosses Q i k ↔ k = moved i e) ∧ (∀ k, Crosses Q (i+1) k ↔ k = moved i e) ∧
    (∀ k, Crosses Q (moved i e) k → k ≠ i → k ≠ i+1 →
      (Earlier Q (moved i e) k i ∧ Earlier Q (moved i e) k (i+1)) ∨
      (Earlier Q (moved i e) i k ∧ Earlier Q (moved i e) (i+1) k)) := by
  refine ⟨?_,?_,?_⟩
  · intro k
    constructor
    · intro h
      obtain ⟨j,eq,t⟩ := touch_left b h
      rw [(only j).mp t] at eq
      exact eq
    · intro h
      rw [h]
      exact cl
  · intro k
    constructor
    · intro h
      obtain ⟨j,eq,t⟩ := touch_right b h
      rw [(only j).mp t] at eq
      exact eq
    · intro h
      rw [h]
      exact cr
  · intro k ck n1 n2
    have bl := crosses_symm cl
    have br := crosses_symm cr
    obtain ⟨_,_,⟨s,t,x,y,ps,pt,px,py,h⟩,_⟩ := id cl
    obtain ⟨_,_,⟨s',t',x',y',ps',pt',px',py',h'⟩,_⟩ := id cr
    obtain ⟨_,hk,⟨X,Y,u,v,pX,pY,pu,pv,q⟩,_⟩ := id ck
    have hl : Hit Q (moved i e) i x y s t := Eq.symm h
    have hr : Hit Q (moved i e) (i+1) x' y' s' t' := Eq.symm h'
    have dl := gq.double (moved i e) i k x y s t X Y u v bl ck (Ne.symm n1)
      (by omega) (by omega) hl q
    have dr := gq.double (moved i e) (i+1) k x' y' s' t' X Y u v br ck (Ne.symm n2)
      (by omega) (by omega) hr q
    have p := on_left b h
    have p' := on_right b h'
    have bad : (∃ j, k = moved i j ∧ Touch P i c j) → False := by
      rintro ⟨j,eq,tj⟩
      rw [(only j).mp tj] at eq
      rw [eq] at ck
      exact not_self Q _ ck
    have c1 := Nat.mul_comm x Y
    have c2 := Nat.mul_comm X y
    have c3 := Nat.mul_comm x' Y
    have c4 := Nat.mul_comm X y'
    by_cases l : Y*x < y*X
    · by_cases m : Y*x' < y'*X
      · exact Or.inl ⟨⟨X,Y,u,v,x,y,s,t,by omega,by omega,q,hl,l⟩,
          ⟨X,Y,u,v,x',y',s',t',by omega,by omega,q,hr,m⟩⟩
      · exact (bad (amid_touch b hk n1 n2 p' p q px' pX (by omega) (Or.inl ps')
          (by omega) (by omega))).elim
    · by_cases m : Y*x' < y'*X
      · exact (bad (amid_touch b hk n1 n2 p p' q px pX (by omega) (Or.inl pt)
          (by omega) (by omega))).elim
      · exact Or.inr ⟨⟨x,y,s,t,X,Y,u,v,by omega,by omega,hl,q,by omega⟩,
          ⟨x',y',s',t',X,Y,u,v,by omega,by omega,hr,q,by omega⟩⟩

#print axioms edge_moved
#print axioms touch_left
#print axioms touch_right
#print axioms amid_touch
#print axioms one_quiet
#print axioms two_quiet
end KT84.Actual
