import KT84Signs_K74

/- KT03 R15 K76. Finite determinant tests that imply Generic, decide
   Crosses and Over, and refute Touch. The tests are sufficient for
   Generic, not necessary: they ask for general position of all rays. -/
namespace KT84.Actual
set_option maxHeartbeats 4000000

def d1 (P : Knot) (i j : Nat) : Int := det (vert P i) (vert P (i+1)) (vert P j)
def d2 (P : Knot) (i j : Nat) : Int := det (vert P i) (vert P (i+1)) (vert P (j+1))
def weight (P : Knot) (i j : Nat) : Nat := (d1 P j i).natAbs + (d2 P j i).natAbs

abbrev Sg (P : Knot) (i j : Nat) : Prop :=
  (d1 P i j < 0 ∧ 0 < d2 P i j ∧ 0 < d1 P j i ∧ d2 P j i < 0) ∨
  (0 < d1 P i j ∧ d2 P i j < 0 ∧ d1 P j i < 0 ∧ 0 < d2 P j i)

theorem crosses_sg (P : Knot) (i j : Nat) :
    Crosses P i j ↔ i < P.length ∧ j < P.length ∧ Sg P i j :=
  crossing_signs P i j

theorem det_turn (b c d : V3) (u v : Int) :
    det (line u v c d) b c = v*det c d b := by
  simp only [det,line,plus,smul]
  grind

theorem rel {a b c d : V3} {s t u v : Int} (h : line s t a b = line u v c d) :
    u*det a b c + v*det a b d = 0 ∧ s*det c d a + t*det c d b = 0 ∧
      s*det a b d + u*det c d b = 0 ∧ s*det a b c = v*det c d b := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [← det_line,← h]
    exact det_own a b s t
  · rw [← det_line,h]
    exact det_own c d u v
  · have k := congrArg (fun w => det w b d) h
    simp only [det_head,det_tail] at k
    omega
  · have k := congrArg (fun w => det w b c) h
    simp only [det_head,det_turn] at k
    exact k

theorem relations {P : Knot} {i j a b c d : Nat} (h : Hit P i j a b c d) :
    (c : Int)*d1 P i j + (d : Int)*d2 P i j = 0 ∧
    (a : Int)*d1 P j i + (b : Int)*d2 P j i = 0 ∧
    (a : Int)*d2 P i j + (c : Int)*d2 P j i = 0 ∧
    (a : Int)*d1 P i j = (d : Int)*d2 P j i := by
  have k : line (a : Int) (b : Int) (vert P i) (vert P (i+1)) =
      line (c : Int) (d : Int) (vert P j) (vert P (j+1)) := h
  exact rel k

theorem drop {n m : Nat} {x y : Int} (e : (n : Int)*x + (m : Int)*y = 0)
    (z : n = 0) (hy : y ≠ 0) : m = 0 := by
  have t : (n : Int)*x = 0 := by simp [z]
  have k : (m : Int)*y = 0 := by omega
  rcases Int.mul_eq_zero.mp k with k | k
  · omega
  · exact absurd k hy

theorem positive {P : Knot} {i j a b c d : Nat} (h1 : d1 P i j ≠ 0)
    (h2 : d2 P i j ≠ 0) (h3 : d1 P j i ≠ 0) (h4 : d2 P j i ≠ 0)
    (pos : 0 < a+b) (h : Hit P i j a b c d) : 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d := by
  obtain ⟨e1,e2,e3,_⟩ := relations h
  have a0 : a ≠ 0 := by
    intro z
    have := drop e2 z h4
    omega
  have b0 : b ≠ 0 := by
    intro z
    have e : (b : Int)*d2 P j i + (a : Int)*d1 P j i = 0 := by omega
    have := drop e z h3
    omega
  have c0 : c ≠ 0 := by
    intro z
    have e : (c : Int)*d2 P j i + (a : Int)*d2 P i j = 0 := by omega
    exact a0 (drop e z h2)
  have d0 : d ≠ 0 := by
    intro z
    have e : (d : Int)*d2 P i j + (c : Int)*d1 P i j = 0 := by omega
    exact c0 (drop e z h1)
  omega

theorem same_sign {y a u w : Int} (hy : 0 < y) (ha : 0 < a) (e : y*u = a*w) :
    (0 < u ↔ 0 < w) ∧ (u = 0 ↔ w = 0) := by
  have pos : ∀ {p q : Int}, 0 < p → 0 < q → 0 < p*q := by
    intro p q hp hq
    exact Int.mul_pos hp hq
  have neg : ∀ {p q : Int}, 0 < p → q < 0 → p*q < 0 := by
    intro p q hp hq
    have k := Int.mul_pos hp (show 0 < -q by omega)
    rw [Int.mul_neg] at k
    omega
  have zer : ∀ {p q : Int}, q = 0 → p*q = 0 := by
    intro p q hq
    rw [hq,Int.mul_zero]
  rcases Int.lt_trichotomy u 0 with hu | hu | hu <;>
    rcases Int.lt_trichotomy w 0 with hw | hw | hw
  · omega
  · have p := neg hy hu
    have q := zer (p := a) hw
    omega
  · have p := neg hy hu
    have q := pos ha hw
    omega
  · have p := zer (p := y) hu
    have q := neg ha hw
    omega
  · omega
  · have p := zer (p := y) hu
    have q := pos ha hw
    omega
  · have p := pos hy hu
    have q := neg ha hw
    omega
  · have p := pos hy hu
    have q := zer (p := a) hw
    omega
  · omega

theorem key {a b c d x1 x2 y1 y2 : Int} (e2 : a*y1 + b*y2 = 0)
    (e3 : a*x2 + c*y2 = 0) (e4 : a*x1 = d*y2) :
    y2*((c+d)-(a+b)) = a*((x1-x2)-(y2-y1)) := by
  have p : y2*((c+d)-(a+b)) = c*y2 + d*y2 - (a*y2 + b*y2) := by
    rw [Int.mul_comm y2 _,Int.sub_mul,Int.add_mul,Int.add_mul]
  have q : a*((x1-x2)-(y2-y1)) = a*x1 - a*x2 - (a*y2 - a*y1) := by
    rw [Int.mul_sub,Int.mul_sub,Int.mul_sub]
  omega

theorem signs_nonzero {P : Knot} {i j : Nat} (g : Sg P i j) :
    d1 P i j ≠ 0 ∧ d2 P i j ≠ 0 ∧ d1 P j i ≠ 0 ∧ d2 P j i ≠ 0 := by
  rcases g with ⟨p,q,r,s⟩ | ⟨p,q,r,s⟩
  · refine ⟨?_,?_,?_,?_⟩ <;> omega
  · refine ⟨?_,?_,?_,?_⟩ <;> omega

/-- The order of the two points on the common ray is read from four
    determinants. The smaller weight lies farther from the origin. -/
theorem weigh {P : Knot} {i j a b c d : Nat} (g : Sg P i j) (pos : 0 < a+b)
    (h : Hit P i j a b c d) :
    (a+b < c+d ↔ weight P i j < weight P j i) ∧
      (a+b = c+d ↔ weight P i j = weight P j i) := by
  obtain ⟨n1,n2,n3,n4⟩ := signs_nonzero g
  obtain ⟨a0,_,_,_⟩ := positive n1 n2 n3 n4 pos h
  obtain ⟨_,e2,e3,e4⟩ := relations h
  have k := key e2 e3 e4
  have ha : (0 : Int) < (a : Int) := by omega
  unfold weight
  rcases g with ⟨p,q,r,s⟩ | ⟨p,q,r,s⟩
  · have flip : (a : Int)*((d2 P i j - d1 P i j) - (d1 P j i - d2 P j i)) =
        -((a : Int)*((d1 P i j - d2 P i j) - (d2 P j i - d1 P j i))) := by
      rw [← Int.mul_neg]
      exact congrArg (fun t => (a : Int)*t) (by omega)
    have e : (-d2 P j i)*(((c : Int)+(d : Int))-((a : Int)+(b : Int))) =
        (a : Int)*((d2 P i j - d1 P i j) - (d1 P j i - d2 P j i)) := by
      rw [Int.neg_mul,k,flip]
    have z := same_sign (show 0 < -d2 P j i by omega) ha e
    constructor
    · have z1 := z.1
      constructor <;> intro t <;> omega
    · have z2 := z.2
      constructor <;> intro t <;> omega
  · have z := same_sign s ha k
    constructor
    · have z1 := z.1
      constructor <;> intro t <;> omega
    · have z2 := z.2
      constructor <;> intro t <;> omega

theorem over_iff (P : Knot) (i j : Nat) :
    Over P i j ↔ Crosses P i j ∧ weight P i j < weight P j i := by
  constructor
  · rintro ⟨cr,a,b,c,d,pos,h,lt⟩
    exact ⟨cr,(weigh ((crosses_sg P i j).mp cr).2.2 pos h).1.mp lt⟩
  · rintro ⟨cr,lt⟩
    have g := ((crosses_sg P i j).mp cr).2.2
    obtain ⟨_,_,⟨a,b,c,d,pa,pb,pc,pd,h⟩,_⟩ := id cr
    have pos : 0 < a+b := by omega
    exact ⟨cr,a,b,c,d,pos,h,(weigh g pos h).1.mpr lt⟩

instance (P : Knot) (i j : Nat) : Decidable (Crosses P i j) :=
  decidable_of_iff _ (crosses_sg P i j).symm
instance (P : Knot) (i j : Nat) : Decidable (Over P i j) :=
  decidable_of_iff _ (over_iff P i j).symm

/-! ## Regularity -/

abbrev Good (P : Knot) : Prop :=
  3 ≤ P.length ∧
  (∀ i, i < P.length → d2 P i (i+1) ≠ 0) ∧
  (∀ i, i < P.length → ∀ j, j < P.length → i ≠ j → (i+1)%P.length ≠ j →
    (j+1)%P.length ≠ i → d1 P i j ≠ 0 ∧ d2 P i j ≠ 0) ∧
  (∀ i, i < P.length → ∀ j, j < P.length → Sg P i j → weight P i j ≠ weight P j i) ∧
  (∀ i, i < P.length → ∀ j, j < P.length → Sg P i j →
    ∀ k, k < P.length → j ≠ k → Sg P i k →
      d1 P j i*d2 P k i ≠ d1 P k i*d2 P j i)

theorem vert_mod (P : Knot) (i : Nat) : vert P (i%P.length) = vert P i := by
  unfold vert
  rw [Nat.mod_mod]

theorem vert_succ (P : Knot) (i : Nat) : vert P (i%P.length+1) = vert P (i+1) := by
  unfold vert
  rw [Nat.mod_add_mod]

theorem det_scale (a b c : V3) (s : Int) : det (smul s a) b c = s*det a b c := by
  simp only [det,smul]
  grind

theorem det_scale' (a b c : V3) (s : Int) : det a (smul s b) c = s*det a b c := by
  simp only [det,smul]
  grind

theorem det_twice (a c : V3) : det a a c = 0 := by
  simp only [det]
  grind

theorem det_last (a b : V3) : det a b b = 0 := by
  simp only [det]
  grind

theorem det_back (a b : V3) : det a b a = 0 := by
  simp only [det]
  grind

theorem arc_zero {a b c : V3} (w : det a b c ≠ 0) {s t : Int}
    (h : smul s a = smul t b) : s = 0 ∧ t = 0 := by
  constructor
  · have p := det_scale a b c s
    rw [h,det_scale,det_twice,Int.mul_zero] at p
    exact (Int.mul_eq_zero.mp p.symm).resolve_right w
  · have p := det_scale' a b c t
    rw [← h,det_scale',det_twice,Int.mul_zero] at p
    exact (Int.mul_eq_zero.mp p.symm).resolve_right w

theorem adjacent {a b d : V3} (w : det a b d ≠ 0) {s t u v : Nat}
    (h : mix s t a b = mix u v b d) : s = 0 ∧ v = 0 := by
  have k : line (s : Int) (t : Int) a b = line (u : Int) (v : Int) b d := h
  have p := (rel k).1
  have q := (rel k).2.2.1
  rw [det_last,Int.mul_zero,Int.zero_add] at p
  have z : det b d b = 0 := det_back b d
  rw [z,Int.mul_zero,Int.add_zero] at q
  have p' := (Int.mul_eq_zero.mp p).resolve_right w
  have q' := (Int.mul_eq_zero.mp q).resolve_right w
  omega

theorem ratio {a b e f y1 y2 z1 z2 : Int} (hb : 0 < b) (hf : 0 < f)
    (p : a*y1 + b*y2 = 0) (q : e*z1 + f*z2 = 0) (r : a*f = e*b) :
    y1*z2 = z1*y2 := by
  have p' : b*y2 = -(a*y1) := by omega
  have q' : f*z2 = -(e*z1) := by omega
  have s : (b*f)*(y1*z2) = -((e*b)*(y1*z1)) := by
    calc (b*f)*(y1*z2) = (b*y1)*(f*z2) := by grind
      _ = (b*y1)*(-(e*z1)) := by rw [q']
      _ = -((e*b)*(y1*z1)) := by grind
  have t : (b*f)*(z1*y2) = -((a*f)*(y1*z1)) := by
    calc (b*f)*(z1*y2) = (f*z1)*(b*y2) := by grind
      _ = (f*z1)*(-(a*y1)) := by rw [p']
      _ = -((a*f)*(y1*z1)) := by grind
  rw [r] at t
  have nz : b*f ≠ 0 := by
    have := Int.mul_pos hb hf
    omega
  exact Int.eq_of_mul_eq_mul_left nz (s.trans t.symm)

theorem good_generic {P : Knot} (g : Good P) : Generic P := by
  obtain ⟨n3,turn,far,space,twice⟩ := g
  refine ⟨n3,?_,?_,?_,?_⟩
  · intro i hi s t h
    exact arc_zero (turn i hi) h
  · intro i j a b c d hi hj ne pos h
    by_cases u : (i+1)%P.length = j
    · have e1 : vert P j = vert P (i+1) := by
        rw [← u]
        exact vert_mod P (i+1)
      have e2 : vert P (j+1) = vert P (i+1+1) := by
        rw [← u]
        exact vert_succ P (i+1)
      unfold Hit at h
      rw [e1,e2] at h
      exact Or.inr (Or.inl ⟨u,adjacent (turn i hi) h⟩)
    by_cases v : (j+1)%P.length = i
    · have e1 : vert P i = vert P (j+1) := by
        rw [← v]
        exact vert_mod P (j+1)
      have e2 : vert P (i+1) = vert P (j+1+1) := by
        rw [← v]
        exact vert_succ P (j+1)
      unfold Hit at h
      rw [e1,e2] at h
      obtain ⟨x,y⟩ := adjacent (turn j hj) h.symm
      exact Or.inr (Or.inr ⟨v,y,x⟩)
    · obtain ⟨h1,h2⟩ := far i hi j hj ne u v
      obtain ⟨h3,h4⟩ := far j hj i hi (Ne.symm ne) v u
      obtain ⟨pa,pb,pc,pd⟩ := positive h1 h2 h3 h4 pos h
      exact Or.inl ⟨hi,hj,⟨a,b,c,d,pa,pb,pc,pd,h⟩,h2⟩
  · intro i j a b c d cr pos h e
    obtain ⟨hi,hj,s⟩ := (crosses_sg P i j).mp cr
    exact space i hi j hj s ((weigh s pos h).2.mp e)
  · intro i j k a b c d e f g h cj ck ne p q hj hk eq
    obtain ⟨hi,lj,sj⟩ := (crosses_sg P i j).mp cj
    obtain ⟨_,lk,sk⟩ := (crosses_sg P i k).mp ck
    obtain ⟨m1,m2,m3,m4⟩ := signs_nonzero sj
    obtain ⟨n1,n2,n3,n4⟩ := signs_nonzero sk
    obtain ⟨_,pb,_,_⟩ := positive m1 m2 m3 m4 p hj
    obtain ⟨_,pf,_,_⟩ := positive n1 n2 n3 n4 q hk
    have r : (a : Int)*(f : Int) = (e : Int)*(b : Int) := by exact_mod_cast eq
    exact twice i hi j lj sj k lk ne sk
      (ratio (show (0 : Int) < (b : Int) by omega) (show (0 : Int) < (f : Int) by omega)
        (relations hj).2.1 (relations hk).2.1 r)

/-! ## Separation from a spherical triangle -/

def dot (w a : V3) : Int := w.x*a.x + w.y*a.y + w.z*a.z

theorem dot_mix (w a b : V3) (s t : Nat) :
    dot w (mix s t a b) = (s : Int)*dot w a + (t : Int)*dot w b := by
  simp only [dot,mix,plus,smul]
  grind

theorem dot_tri (w a c b : V3) (r s t : Nat) :
    dot w (tri r s t a c b) =
      (r : Int)*dot w a + (s : Int)*dot w c + (t : Int)*dot w b := by
  simp only [dot,tri,mix,plus,smul]
  grind

/-- A plane through the origin with c strictly on one side, a and b not
    on the other and not both on it, and edge j not on the side of c. -/
abbrev Sep (P : Knot) (i : Nat) (c : V3) (j : Nat) (w : V3) : Prop :=
  0 ≤ dot w (vert P i) ∧ 0 ≤ dot w (vert P (i+1)) ∧ 0 < dot w c ∧
  (0 < dot w (vert P i) ∨ 0 < dot w (vert P (i+1))) ∧
  dot w (vert P j) ≤ 0 ∧ dot w (vert P (j+1)) ≤ 0

theorem no_touch {P : Knot} {i j : Nat} {c w : V3} (s : Sep P i c j w) :
    ¬Touch P i c j := by
  rintro ⟨_,_,x,y,r,m,t,_,e,no⟩
  obtain ⟨ha,hb,hc,one,hu,hv⟩ := s
  have k := congrArg (dot w) e
  rw [dot_mix,dot_tri] at k
  have nn : ∀ (n : Nat) {q : Int}, 0 ≤ q → 0 ≤ (n : Int)*q := by
    intro n q hq
    exact Int.mul_nonneg (show (0 : Int) ≤ (n : Int) by omega) hq
  have np : ∀ (n : Nat) {q : Int}, q ≤ 0 → (n : Int)*q ≤ 0 := by
    intro n q hq
    have z := Int.mul_nonneg (show (0 : Int) ≤ (n : Int) by omega) (show 0 ≤ -q by omega)
    rw [Int.mul_neg] at z
    omega
  have k1 := nn r ha
  have k2 := nn m (Int.le_of_lt hc)
  have k3 := nn t hb
  have k4 := np x hu
  have k5 := np y hv
  have zero : ∀ (n : Nat) {q : Int}, 0 < q → (n : Int)*q = 0 → n = 0 := by
    intro n q hq z
    rcases Int.mul_eq_zero.mp z with z | z <;> omega
  apply no
  refine ⟨zero m hc (by omega),?_⟩
  rcases one with h | h
  · exact Or.inl (zero r h (by omega))
  · exact Or.inr (zero t h (by omega))

theorem touch_one {P : Knot} {i e : Nat} {c : V3} (yes : Touch P i c e)
    (W : List V3) (no : ∀ j, j < P.length → j ≠ i → j ≠ e →
      Sep P i c j (W[j]?.getD ⟨0,0,0⟩)) : ∀ j, Touch P i c j ↔ j = e := by
  intro j
  constructor
  · intro t
    by_cases h : j = e
    · exact h
    · exact absurd t (no_touch (no j t.1 t.2.1 h))
  · intro h
    rw [h]
    exact yes

theorem touch_two {P : Knot} {i e f : Nat} {c : V3} (ye : Touch P i c e)
    (yf : Touch P i c f) (W : List V3) (no : ∀ j, j < P.length → j ≠ i → j ≠ e →
      j ≠ f → Sep P i c j (W[j]?.getD ⟨0,0,0⟩)) :
    ∀ j, Touch P i c j ↔ j = e ∨ j = f := by
  intro j
  constructor
  · intro t
    by_cases h : j = e
    · exact Or.inl h
    by_cases k : j = f
    · exact Or.inr k
    · exact absurd t (no_touch (no j t.1 t.2.1 h k))
  · intro h
    rcases h with h | h
    · rw [h]
      exact ye
    · rw [h]
      exact yf

#print axioms weigh
#print axioms over_iff
#print axioms good_generic
#print axioms no_touch
#print axioms touch_one
#print axioms touch_two
end KT84.Actual
