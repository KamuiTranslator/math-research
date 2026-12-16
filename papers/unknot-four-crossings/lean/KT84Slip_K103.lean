import KT84Twin_K102

/- KT03 R25 K103. One vertex travels along a segment and the picture is
   regular at every rational time. Then the crossings, their heights,
   hands and their order along the trip do not change. A change would
   have a first time; that time is rational, and the picture there is not
   regular. -/
namespace KT84.Actual
open H7.Raw H7.Raw.Local KT84.Surface
set_option maxHeartbeats 4000000

/-! ## 1. A rational zero -/

theorem root_of {p q : Int} (h : (0 < p ∧ q < 0) ∨ (p < 0 ∧ 0 < q)) :
    ∃ s t : Nat, 0 < s+t ∧ (s : Int)*p+(t : Int)*q = 0 := by
  refine ⟨q.natAbs,p.natAbs,by omega,?_⟩
  have c := Int.mul_comm p q
  rcases h with ⟨a,b⟩ | ⟨a,b⟩
  · rw [show ((q.natAbs : Nat) : Int) = -q by omega,
      show ((p.natAbs : Nat) : Int) = p by omega,Int.neg_mul]
    omega
  · rw [show ((q.natAbs : Nat) : Int) = q by omega,
      show ((p.natAbs : Nat) : Int) = -p by omega,Int.neg_mul]
    omega

/-- Affine functions, positive at the start and not all at the end, have a
    time at which none is negative and one is zero. -/
theorem first_zero : ∀ l : List (Int × Int), (∀ x, x ∈ l → 0 < x.1) →
    (∃ x, x ∈ l ∧ x.2 ≤ 0) → ∃ s t : Nat, 0 < s+t ∧
      (∀ x, x ∈ l → 0 ≤ (s : Int)*x.1+(t : Int)*x.2) ∧
      ∃ x, x ∈ l ∧ (s : Int)*x.1+(t : Int)*x.2 = 0 := by
  intro l
  induction l with
  | nil =>
    rintro _ ⟨x,hx,_⟩
    cases hx
  | cons y l ih =>
    obtain ⟨p,q⟩ := y
    intro start stop
    have hp : 0 < p := start (p,q) (List.mem_cons.mpr (Or.inl rfl))
    have tail : ∀ x, x ∈ l → 0 < x.1 := fun x hx => start x (List.mem_cons_of_mem _ hx)
    -- the zero of the head, if the others allow it
    have head : q ≤ 0 → (∀ x, x ∈ l → 0 ≤ (-q)*x.1+p*x.2) → ∃ s t : Nat, 0 < s+t ∧
        (∀ x, x ∈ (p,q)::l → 0 ≤ (s : Int)*x.1+(t : Int)*x.2) ∧
        ∃ x, x ∈ (p,q)::l ∧ (s : Int)*x.1+(t : Int)*x.2 = 0 := by
      intro hq rest
      have e1 : (((-q).toNat : Nat) : Int) = -q := by omega
      have e2 : ((p.toNat : Nat) : Int) = p := by omega
      have z : (-q)*p+p*q = 0 := by
        have c := Int.mul_comm p q
        rw [Int.neg_mul]
        omega
      refine ⟨(-q).toNat,p.toNat,by omega,?_,(p,q),List.mem_cons.mpr (Or.inl rfl),?_⟩
      · intro x hx
        rw [e1,e2]
        rcases List.mem_cons.mp hx with e | hx
        · rw [e]
          show 0 ≤ (-q)*p+p*q
          omega
        · exact rest x hx
      · rw [e1,e2]
        exact z
    by_cases h : ∃ x, x ∈ l ∧ x.2 ≤ 0
    · obtain ⟨s,t,pos,all,x,hx,z⟩ := ih tail h
      by_cases k : 0 ≤ (s : Int)*p+(t : Int)*q
      · refine ⟨s,t,pos,?_,x,List.mem_cons_of_mem _ hx,z⟩
        intro u hu
        rcases List.mem_cons.mp hu with e | hu
        · rw [e]
          exact k
        · exact all u hu
      · have sp : 0 ≤ (s : Int)*p := Int.mul_nonneg (by omega) (by omega)
        have ht : 0 < (t : Int) := by
          rcases Nat.eq_zero_or_pos t with e | e
          · exfalso
            apply k
            rw [e]
            show 0 ≤ (s : Int)*p+0*q
            rw [Int.zero_mul]
            omega
          · omega
        have hq : q ≤ 0 := by
          apply Int.not_lt.mp
          intro c
          have := Int.mul_pos ht c
          omega
        apply head hq
        intro u hu
        apply Int.not_lt.mp
        intro c
        have u1 := tail u hu
        have u2 := all u hu
        have a1 := Int.mul_neg_of_pos_of_neg ht c
        have a2 := Int.mul_nonneg (show 0 ≤ p by omega) u2
        have a3 := Int.mul_pos u1 (show 0 < -((s : Int)*p+(t : Int)*q) by omega)
        have id : (t : Int)*((-q)*u.1+p*u.2) = p*((s : Int)*u.1+(t : Int)*u.2) +
            u.1*(-((s : Int)*p+(t : Int)*q)) := by grind
        omega
    · have hq : q ≤ 0 := by
        obtain ⟨x,hx,le⟩ := stop
        rcases List.mem_cons.mp hx with e | hx
        · rw [e] at le
          exact le
        · exact absurd ⟨x,hx,le⟩ h
      apply head hq
      intro u hu
      have u1 := tail u hu
      have u2 : 0 < u.2 := by
        apply Int.not_le.mp
        intro c
        exact h ⟨u,hu,c⟩
      have a1 := Int.mul_nonneg (show 0 ≤ -q by omega) (show 0 ≤ u.1 by omega)
      have a2 := Int.mul_pos hp u2
      omega

theorem four_zero {a b c d a' b' c' d' : Int} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (no : ¬(0 < a' ∧ 0 < b' ∧ 0 < c' ∧ 0 < d')) :
    ∃ s t : Nat, 0 < s+t ∧ 0 ≤ (s : Int)*a+(t : Int)*a' ∧ 0 ≤ (s : Int)*b+(t : Int)*b' ∧
      0 ≤ (s : Int)*c+(t : Int)*c' ∧ 0 ≤ (s : Int)*d+(t : Int)*d' ∧
      ((s : Int)*a+(t : Int)*a' = 0 ∨ (s : Int)*b+(t : Int)*b' = 0 ∨
        (s : Int)*c+(t : Int)*c' = 0 ∨ (s : Int)*d+(t : Int)*d' = 0) := by
  have i1 : (a,a') ∈ [(a,a'),(b,b'),(c,c'),(d,d')] := by simp
  have i2 : (b,b') ∈ [(a,a'),(b,b'),(c,c'),(d,d')] := by simp
  have i3 : (c,c') ∈ [(a,a'),(b,b'),(c,c'),(d,d')] := by simp
  have i4 : (d,d') ∈ [(a,a'),(b,b'),(c,c'),(d,d')] := by simp
  have four : ∀ x, x ∈ [(a,a'),(b,b'),(c,c'),(d,d')] →
      x = (a,a') ∨ x = (b,b') ∨ x = (c,c') ∨ x = (d,d') := by
    intro x hx
    simpa using hx
  obtain ⟨s,t,pos,all,x,hx,z⟩ := first_zero [(a,a'),(b,b'),(c,c'),(d,d')]
    (by
      intro x hx
      rcases four x hx with e | e | e | e
      · rw [e]
        exact ha
      · rw [e]
        exact hb
      · rw [e]
        exact hc
      · rw [e]
        exact hd)
    (by
      apply Classical.byContradiction
      intro k
      have big : ∀ x, x ∈ [(a,a'),(b,b'),(c,c'),(d,d')] → 0 < x.2 := by
        intro x hx
        apply Int.not_le.mp
        intro l
        exact k ⟨x,hx,l⟩
      exact no ⟨big _ i1,big _ i2,big _ i3,big _ i4⟩)
  refine ⟨s,t,pos,all _ i1,all _ i2,all _ i3,all _ i4,?_⟩
  rcases four x hx with e | e | e | e
  · rw [e] at z
    exact Or.inl z
  · rw [e] at z
    exact Or.inr (Or.inl z)
  · rw [e] at z
    exact Or.inr (Or.inr (Or.inl z))
  · rw [e] at z
    exact Or.inr (Or.inr (Or.inr z))

/-! ## 2. One moving vertex -/

/-- P and Q differ in vertex m only, and every picture between them with
    rational parameter is regular. -/
structure Slip (P Q : Knot) (m : Nat) : Prop where
  len : Q.length = P.length
  big : 3 ≤ P.length
  rest : ∀ k, k % P.length ≠ m → vert Q k = vert P k
  clear : ∀ s t : Nat, 0 < s+t → ∃ R : Knot, Generic R ∧ R.length = P.length ∧
    ∀ k, vert R k = line (s : Int) (t : Int) (vert P k) (vert Q k)

theorem line_comm (s t : Int) (a b : V3) : line s t a b = line t s b a := by
  simp only [line,plus,smul,V3.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> omega

theorem slip_back {P Q : Knot} {m : Nat} (h : Slip P Q m) : Slip Q P m := by
  have l := h.len
  have b := h.big
  refine ⟨l.symm,by omega,?_,?_⟩
  · intro k hk
    rw [l] at hk
    exact (h.rest k hk).symm
  · intro s t pos
    obtain ⟨R,g,lr,v⟩ := h.clear t s (by omega)
    refine ⟨R,g,by omega,?_⟩
    intro k
    rw [v k]
    exact line_comm _ _ _ _

theorem same_vert (P : Knot) {i j : Nat} (e : i % P.length = j % P.length) :
    vert P i = vert P j := by
  unfold vert
  rw [e]

theorem succ_apart {n : Nat} (big : 2 ≤ n) (i : Nat) : (i+1) % n ≠ i % n := by
  intro e
  rw [← Nat.mod_add_mod i n 1] at e
  have lt := Nat.mod_lt i (show 0 < n by omega)
  by_cases h : i % n+1 < n
  · rw [Nat.mod_eq_of_lt h] at e
    omega
  · have k : i % n+1 = n := by omega
    rw [k,Nat.mod_self] at e
    omega

theorem succ_same {n i j : Nat} (hi : i < n) (hj : j < n) (e : (i+1) % n = (j+1) % n) :
    i = j := by
  by_cases h : i+1 < n
  · by_cases k : j+1 < n
    · rw [Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt k] at e
      omega
    · have k' : j+1 = n := by omega
      rw [Nat.mod_eq_of_lt h,k',Nat.mod_self] at e
      omega
  · have h' : i+1 = n := by omega
    by_cases k : j+1 < n
    · rw [Nat.mod_eq_of_lt k,h',Nat.mod_self] at e
      omega
    · omega

/-- The four ends of two crossing edges are different vertices. -/
theorem pat_apart {P : Knot} {i j : Nat} (n1 : d1 P i j ≠ 0) (n2 : d2 P i j ≠ 0) :
    i % P.length ≠ j % P.length ∧ (i+1) % P.length ≠ j % P.length ∧
    i % P.length ≠ (j+1) % P.length ∧ (i+1) % P.length ≠ (j+1) % P.length := by
  refine ⟨?_,?_,?_,?_⟩
  · intro e
    apply n1
    unfold d1
    rw [← same_vert P e]
    exact det_back _ _
  · intro e
    apply n1
    unfold d1
    rw [← same_vert P e]
    exact det_last _ _
  · intro e
    apply n2
    unfold d2
    rw [← same_vert P e]
    exact det_back _ _
  · intro e
    apply n2
    unfold d2
    rw [← same_vert P e]
    exact det_last _ _

/-! ## 3. Determinants are affine in the time -/

theorem line_same (s t : Int) (a : V3) : line s t a a = smul (s+t) a := by
  simp only [line,plus,smul,V3.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> grind

theorem det_first (a a' b c : V3) (s t : Int) :
    det (line s t a a') b c = s*det a b c + t*det a' b c := by
  simp only [det,line,plus,smul]
  grind

theorem det_second (a b b' c : V3) (s t : Int) :
    det a (line s t b b') c = s*det a b c + t*det a b' c := by
  simp only [det,line,plus,smul]
  grind

theorem det_third (a b c : V3) (s : Int) : det a b (smul s c) = s*det a b c := by
  simp only [det,smul]
  grind

theorem det_mid {a b c a' b' c' : V3} (s t : Int)
    (h : (a' = a ∧ b' = b) ∨ (a' = a ∧ c' = c) ∨ (b' = b ∧ c' = c) ∨
      (a = c ∧ a' = c') ∨ (b = c ∧ b' = c')) :
    det (line s t a a') (line s t b b') (line s t c c') =
      (s+t)*((s+t)*(s*det a b c + t*det a' b' c')) := by
  rcases h with ⟨e,f⟩ | ⟨e,f⟩ | ⟨e,f⟩ | ⟨e,f⟩ | ⟨e,f⟩
  · rw [e,f,line_same,line_same,det_scale,det_scale',det_line]
  · rw [e,f,line_same,line_same,det_scale,det_third,det_second]
  · rw [e,f,line_same,line_same,det_scale',det_third,det_first]
  · rw [e,f]
    simp only [det_back,Int.mul_zero,Int.add_zero]
  · rw [e,f]
    simp only [det_last,Int.mul_zero,Int.add_zero]

theorem mid_det {P Q R : Knot} {m : Nat} (h : Slip P Q m) {s t : Nat}
    (v : ∀ k, vert R k = line (s : Int) (t : Int) (vert P k) (vert Q k)) (x y z : Nat)
    (ne : x % P.length ≠ y % P.length) :
    det (vert R x) (vert R y) (vert R z) = ((s : Int)+(t : Int))*(((s : Int)+(t : Int))*
      ((s : Int)*det (vert P x) (vert P y) (vert P z) +
        (t : Int)*det (vert Q x) (vert Q y) (vert Q z))) := by
  rw [v x,v y,v z]
  apply det_mid
  have onQ : ∀ i j, i % P.length = j % P.length → vert Q i = vert Q j := by
    intro i j e
    apply same_vert
    rw [h.len]
    exact e
  by_cases zm : z % P.length = m
  · by_cases xm : x % P.length = m
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨same_vert P (xm.trans zm.symm),onQ _ _ (xm.trans zm.symm)⟩)))
    by_cases ym : y % P.length = m
    · exact Or.inr (Or.inr (Or.inr (Or.inr
        ⟨same_vert P (ym.trans zm.symm),onQ _ _ (ym.trans zm.symm)⟩)))
    · exact Or.inl ⟨h.rest x xm,h.rest y ym⟩
  · by_cases xm : x % P.length = m
    · have ym : y % P.length ≠ m := fun e => ne (xm.trans e.symm)
      exact Or.inr (Or.inr (Or.inl ⟨h.rest y ym,h.rest z zm⟩))
    · exact Or.inr (Or.inl ⟨h.rest x xm,h.rest z zm⟩)

theorem mid_d {P Q R : Knot} {m : Nat} (h : Slip P Q m) {s t : Nat}
    (v : ∀ k, vert R k = line (s : Int) (t : Int) (vert P k) (vert Q k)) (i j : Nat) :
    d1 R i j = ((s : Int)+(t : Int))*(((s : Int)+(t : Int))*
      ((s : Int)*d1 P i j + (t : Int)*d1 Q i j)) ∧
    d2 R i j = ((s : Int)+(t : Int))*(((s : Int)+(t : Int))*
      ((s : Int)*d2 P i j + (t : Int)*d2 Q i j)) := by
  have b := h.big
  have ne := (succ_apart (show 2 ≤ P.length by omega) i).symm
  exact ⟨mid_det h v i (i+1) j ne,mid_det h v i (i+1) (j+1) ne⟩

theorem still {P Q : Knot} {m : Nat} (h : Slip P Q m) {x y z : Nat}
    (hx : x % P.length ≠ m) (hy : y % P.length ≠ m) (hz : z % P.length ≠ m) :
    det (vert Q x) (vert Q y) (vert Q z) = det (vert P x) (vert P y) (vert P z) := by
  rw [h.rest x hx,h.rest y hy,h.rest z hz]

/-! ## 4. A crossing stays -/

theorem pat_fixed {P Q : Knot} {m i j : Nat} (h : Slip P Q m) (p : Pat P i j) :
    d1 Q i j = d1 P i j ∨ d2 Q i j = d2 P i j ∨ d1 Q j i = d1 P j i ∨
      d2 Q j i = d2 P j i := by
  obtain ⟨p1,p2,_,_⟩ := p
  obtain ⟨a1,a2,a3,a4⟩ := pat_apart (show d1 P i j ≠ 0 by omega) (show d2 P i j ≠ 0 by omega)
  have b := h.big
  have si := succ_apart (show 2 ≤ P.length by omega) i
  have sj := succ_apart (show 2 ≤ P.length by omega) j
  by_cases im : i % P.length = m
  · refine Or.inr (Or.inr (Or.inr (still h ?_ ?_ ?_)))
    · exact fun e => a1 (im.trans e.symm)
    · exact fun e => a3 (im.trans e.symm)
    · exact fun e => si (e.trans im.symm)
  by_cases i1 : (i+1) % P.length = m
  · refine Or.inr (Or.inr (Or.inl (still h ?_ ?_ im)))
    · exact fun e => a2 (i1.trans e.symm)
    · exact fun e => a4 (i1.trans e.symm)
  by_cases jm : j % P.length = m
  · exact Or.inr (Or.inl (still h im i1 (fun e => sj (e.trans jm.symm))))
  · exact Or.inl (still h im i1 jm)

theorem none_zero {a b : V3} {u v : Int} (g : ∀ s t : Int, smul s a = smul t b →
    s = 0 ∧ t = 0) (h : line u v a b = line 0 0 a b) : u = 0 ∧ v = 0 := by
  have k : smul u a = smul (-v) b := by
    simp only [line,plus,smul,V3.mk.injEq] at h ⊢
    obtain ⟨h1,h2,h3⟩ := h
    rw [Int.neg_mul,Int.neg_mul,Int.neg_mul]
    refine ⟨?_,?_,?_⟩ <;> omega
  obtain ⟨x,y⟩ := g u (-v) k
  omega

theorem line_zero (a b : V3) : line 0 0 a b = ⟨0,0,0⟩ := by
  simp [line,plus,smul]

/-- Weak signs, one zero but not all: the closed arcs meet and the picture
    is not regular, unless the two edges have a common vertex. -/
theorem no_border {R : Knot} {i j : Nat} (g : Generic R) (hi : i < R.length)
    (hj : j < R.length) (ne : i ≠ j) (n1 : (i+1) % R.length ≠ j)
    (n2 : (j+1) % R.length ≠ i) (a : d1 R i j ≤ 0) (b : 0 ≤ d2 R i j)
    (c : 0 ≤ d1 R j i) (d : d2 R j i ≤ 0)
    (zero : d1 R i j = 0 ∨ d2 R i j = 0 ∨ d1 R j i = 0 ∨ d2 R j i = 0)
    (some' : d1 R i j ≠ 0 ∨ d2 R i j ≠ 0 ∨ d1 R j i ≠ 0 ∨ d2 R j i ≠ 0) : False := by
  have hit : Hit R i j (-d2 R j i).toNat (d1 R j i).toNat (d2 R i j).toNat
      (-d1 R i j).toNat := by
    unfold Hit
    rw [mix_line,mix_line,Int.toNat_of_nonneg (show 0 ≤ -d2 R j i by omega),
      Int.toNat_of_nonneg c,Int.toNat_of_nonneg b,
      Int.toNat_of_nonneg (show 0 ≤ -d1 R i j by omega)]
    exact meet_line _ _ _ _
  have line' : line (-d2 R j i) (d1 R j i) (vert R i) (vert R (i+1)) =
      line (d2 R i j) (-d1 R i j) (vert R j) (vert R (j+1)) := meet_line _ _ _ _
  have pos : 0 < (-d2 R j i).toNat+(d1 R j i).toNat := by
    apply Nat.pos_of_ne_zero
    intro z
    have z1 : d2 R j i = 0 := by omega
    have z2 : d1 R j i = 0 := by omega
    rw [z1,z2,Int.neg_zero,line_zero,← line_zero (vert R j) (vert R (j+1))] at line'
    have k := none_zero (g.arc j hj) line'.symm
    omega
  rcases g.meet i j _ _ _ _ hi hj ne pos hit with cr | ⟨u,_⟩ | ⟨u,_⟩
  · obtain ⟨m1,m2,m3,m4⟩ := signs_nonzero ((crosses_sg R i j).mp cr).2.2
    omega
  · exact n1 u
  · exact n2 u

theorem square_pos {s t : Nat} (pos : 0 < s+t) (x : Int) :
    (0 ≤ x → 0 ≤ ((s : Int)+(t : Int))*(((s : Int)+(t : Int))*x)) ∧
    (0 < x → 0 < ((s : Int)+(t : Int))*(((s : Int)+(t : Int))*x)) ∧
    (x = 0 → ((s : Int)+(t : Int))*(((s : Int)+(t : Int))*x) = 0) ∧
    (x < 0 → ((s : Int)+(t : Int))*(((s : Int)+(t : Int))*x) < 0) := by
  have n : 0 < (s : Int)+(t : Int) := by omega
  refine ⟨?_,?_,?_,?_⟩
  · intro h
    exact Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) h)
  · intro h
    exact Int.mul_pos n (Int.mul_pos n h)
  · intro h
    rw [h,Int.mul_zero,Int.mul_zero]
  · intro h
    exact Int.mul_neg_of_pos_of_neg n (Int.mul_neg_of_pos_of_neg n h)

theorem pat_keep {P Q : Knot} {m i j : Nat} (h : Slip P Q m) (hi : i < P.length)
    (hj : j < P.length) (p : Pat P i j) : Pat Q i j := by
  have fix := pat_fixed h p
  obtain ⟨p1,p2,p3,p4⟩ := p
  apply Classical.byContradiction
  intro no
  obtain ⟨s,t,pos,w1,w2,w3,w4,z⟩ := four_zero (a := -d1 P i j) (b := d2 P i j)
    (c := d1 P j i) (d := -d2 P j i) (a' := -d1 Q i j) (b' := d2 Q i j)
    (c' := d1 Q j i) (d' := -d2 Q j i) (by omega) p2 p3 (by omega) (by
      rintro ⟨a,b,c,d⟩
      exact no ⟨by omega,b,c,by omega⟩)
  obtain ⟨R,g,lr,v⟩ := h.clear s t pos
  obtain ⟨r1,r2⟩ := mid_d h v i j
  obtain ⟨r3,r4⟩ := mid_d h v j i
  simp only [Int.mul_neg] at w1 w4 z
  have b := h.big
  obtain ⟨a1,a2,a3,a4⟩ := pat_apart (show d1 P i j ≠ 0 by omega) (show d2 P i j ≠ 0 by omega)
  rw [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at a1
  rw [Nat.mod_eq_of_lt hj] at a2
  rw [Nat.mod_eq_of_lt hi] at a3
  -- the value that does not depend on the time
  have strict : ∀ x y : Int, y = x → x ≠ 0 → (s : Int)*x+(t : Int)*y ≠ 0 := by
    intro x y e nz k
    rw [e,← Int.add_mul] at k
    rcases Int.mul_eq_zero.mp k with k | k
    · omega
    · exact nz k
  generalize hx1 : (s : Int)*d1 P i j+(t : Int)*d1 Q i j = x1 at r1
  generalize hx2 : (s : Int)*d2 P i j+(t : Int)*d2 Q i j = x2 at r2
  generalize hx3 : (s : Int)*d1 P j i+(t : Int)*d1 Q j i = x3 at r3
  generalize hx4 : (s : Int)*d2 P j i+(t : Int)*d2 Q j i = x4 at r4
  have u1 : x1 ≤ 0 := by omega
  have u2 : 0 ≤ x2 := by omega
  have u3 : 0 ≤ x3 := by omega
  have u4 : x4 ≤ 0 := by omega
  have q1 := square_pos pos x1
  have q2 := square_pos pos x2
  have q3 := square_pos pos x3
  have q4 := square_pos pos x4
  rw [← r1] at q1
  rw [← r2] at q2
  rw [← r3] at q3
  rw [← r4] at q4
  have weak : ∀ {x y : Int}, (x = 0 → y = 0) → (x < 0 → y < 0) → x ≤ 0 → y ≤ 0 := by
    intro x y e1 e2 le
    rcases Int.lt_trichotomy x 0 with k | k | k
    · have := e2 k
      omega
    · have := e1 k
      omega
    · omega
  have far : ∀ {x y : Int}, (0 < x → 0 < y) → (x < 0 → y < 0) → x ≠ 0 → y ≠ 0 := by
    intro x y e1 e2 nz
    rcases Int.lt_trichotomy x 0 with k | k | k
    · have := e2 k
      omega
    · exact absurd k nz
    · have := e1 k
      omega
  refine no_border g (by omega) (by omega) a1 (by rw [lr]; exact a2)
    (by rw [lr]; exact fun e => a3 e.symm) (weak q1.2.2.1 q1.2.2.2 u1) (q2.1 u2) (q3.1 u3)
    (weak q4.2.2.1 q4.2.2.2 u4) ?_ ?_
  · rcases z with z | z | z | z
    · exact Or.inl (q1.2.2.1 (by omega))
    · exact Or.inr (Or.inl (q2.2.2.1 (by omega)))
    · exact Or.inr (Or.inr (Or.inl (q3.2.2.1 (by omega))))
    · exact Or.inr (Or.inr (Or.inr (q4.2.2.1 (by omega))))
  · rcases fix with f | f | f | f
    · have k := strict _ _ f (by omega)
      rw [hx1] at k
      exact Or.inl (far q1.2.1 q1.2.2.2 k)
    · have k := strict _ _ f (by omega)
      rw [hx2] at k
      exact Or.inr (Or.inl (far q2.2.1 q2.2.2.2 k))
    · have k := strict _ _ f (by omega)
      rw [hx3] at k
      exact Or.inr (Or.inr (Or.inl (far q3.2.1 q3.2.2.2 k)))
    · have k := strict _ _ f (by omega)
      rw [hx4] at k
      exact Or.inr (Or.inr (Or.inr (far q4.2.1 q4.2.2.2 k)))

theorem cross_keep {P Q : Knot} {m i j : Nat} (h : Slip P Q m) (c : Crosses P i j) :
    Crosses Q i j := by
  obtain ⟨hi,hj,p⟩ := (crosses_pat P i j).mp c
  rw [crosses_pat,h.len]
  refine ⟨hi,hj,?_⟩
  rcases p with p | p
  · exact Or.inl (pat_keep h hi hj p)
  · exact Or.inr (pat_keep h hj hi p)

/-- Equal signs at both ends give the same sign in between. -/
theorem mix_sign {s t : Nat} (pos : 0 < s+t) {x y : Int} :
    (0 < x → 0 < y → 0 < (s : Int)*x+(t : Int)*y) ∧
    (x < 0 → y < 0 → (s : Int)*x+(t : Int)*y < 0) := by
  have one : ∀ {u v : Int}, 0 < u → 0 < v → 0 < (s : Int)*u+(t : Int)*v := by
    intro u v hu hv
    have a := Int.mul_nonneg (show 0 ≤ (s : Int) by omega) (show 0 ≤ u by omega)
    have b := Int.mul_nonneg (show 0 ≤ (t : Int) by omega) (show 0 ≤ v by omega)
    rcases Nat.eq_zero_or_pos s with e | e
    · have := Int.mul_pos (show 0 < (t : Int) by omega) hv
      omega
    · have := Int.mul_pos (show 0 < (s : Int) by omega) hu
      omega
  refine ⟨fun a b => one a b,?_⟩
  intro a b
  have k := one (show 0 < -x by omega) (show 0 < -y by omega)
  rw [Int.mul_neg,Int.mul_neg] at k
  omega

theorem pat_mid {P Q R : Knot} {m i j s t : Nat} (h : Slip P Q m) (pos : 0 < s+t)
    (v : ∀ k, vert R k = line (s : Int) (t : Int) (vert P k) (vert Q k))
    (p : Pat P i j) (q : Pat Q i j) : Pat R i j := by
  obtain ⟨r1,r2⟩ := mid_d h v i j
  obtain ⟨r3,r4⟩ := mid_d h v j i
  obtain ⟨p1,p2,p3,p4⟩ := p
  obtain ⟨q1,q2,q3,q4⟩ := q
  unfold Pat
  rw [r1,r2,r3,r4]
  exact ⟨(square_pos pos _).2.2.2 ((mix_sign pos).2 p1 q1),
    (square_pos pos _).2.1 ((mix_sign pos).1 p2 q2),
    (square_pos pos _).2.1 ((mix_sign pos).1 p3 q3),
    (square_pos pos _).2.2.2 ((mix_sign pos).2 p4 q4)⟩

theorem cross_mid {P Q R : Knot} {m i j s t : Nat} (h : Slip P Q m) (pos : 0 < s+t)
    (lr : R.length = P.length)
    (v : ∀ k, vert R k = line (s : Int) (t : Int) (vert P k) (vert Q k))
    (c : Crosses P i j) : Crosses R i j := by
  obtain ⟨hi,hj,p⟩ := (crosses_pat P i j).mp c
  rw [crosses_pat,lr]
  refine ⟨hi,hj,?_⟩
  rcases p with p | p
  · exact Or.inl (pat_mid h pos v p (pat_keep h hi hj p))
  · exact Or.inr (pat_mid h pos v p (pat_keep h hj hi p))

/-! ## 5. Height stays -/

def slant (P : Knot) (i j : Nat) : Int := gap P i j + gap P j i

theorem gap_sign {P : Knot} {i j : Nat} (p : Pat P i j) : gap P i j < 0 ∧ 0 < gap P j i := by
  obtain ⟨p1,p2,p3,p4⟩ := p
  unfold gap
  omega

theorem over_slant {P : Knot} {i j : Nat} (c : Crosses P i j) :
    (Pat P i j → (Over P i j ↔ slant P i j < 0)) ∧
    (Pat P j i → (Over P i j ↔ 0 < slant P i j)) := by
  rw [over_gap c]
  unfold slant
  constructor
  · intro p
    obtain ⟨a,b⟩ := gap_sign p
    constructor <;> intro _ <;> omega
  · intro p
    obtain ⟨a,b⟩ := gap_sign p
    constructor <;> intro _ <;> omega

theorem slant_ne {P : Knot} {i j : Nat} (g : Generic P) (c : Crosses P i j) :
    slant P i j ≠ 0 := by
  intro z
  have f := over_flip g c
  rw [over_gap c,over_gap (crosses_symm c)] at f
  unfold slant at z
  have e : (gap P i j).natAbs = (gap P j i).natAbs := by omega
  rw [e] at f
  exact absurd (f.mpr (Nat.lt_irrefl _)) (Nat.lt_irrefl _)

theorem slant_keep {P Q : Knot} {m i j : Nat} (h : Slip P Q m) (c : Crosses P i j) :
    ¬((0 < slant P i j ∧ slant Q i j < 0) ∨ (slant P i j < 0 ∧ 0 < slant Q i j)) := by
  intro flip
  obtain ⟨s,t,pos,z⟩ := root_of flip
  obtain ⟨R,g,lr,v⟩ := h.clear s t pos
  apply slant_ne g (cross_mid h pos lr v c)
  obtain ⟨r1,r2⟩ := mid_d h v i j
  obtain ⟨r3,r4⟩ := mid_d h v j i
  have e : slant R i j = ((s : Int)+(t : Int))*(((s : Int)+(t : Int))*
      ((s : Int)*slant P i j+(t : Int)*slant Q i j)) := by
    unfold slant gap
    rw [r1,r2,r3,r4]
    generalize (s : Int)+(t : Int) = k
    grind
  rw [e,z,Int.mul_zero,Int.mul_zero]

theorem over_keep {P Q : Knot} {m i j : Nat} (gq : Generic Q) (h : Slip P Q m)
    (o : Over P i j) : Over Q i j := by
  have c := o.1
  have c' := cross_keep h c
  have no := slant_keep h c
  have nz := slant_ne gq c'
  obtain ⟨hi,hj,p⟩ := (crosses_pat P i j).mp c
  rcases p with p | p
  · have a := ((over_slant c).1 p).mp o
    exact ((over_slant c').1 (pat_keep h hi hj p)).mpr (by omega)
  · have a := ((over_slant c).2 p).mp o
    exact ((over_slant c').2 (pat_keep h hj hi p)).mpr (by omega)

/-! ## 6. Order stays -/

theorem lead_ne {P : Knot} {i j k : Nat} (g : Generic P) (cj : Crosses P i j)
    (ck : Crosses P i k) (ne : j ≠ k) : lead P i j k ≠ 0 := by
  intro z
  unfold lead at z
  have e : (d1 P j i*d2 P k i).natAbs = (d1 P k i*d2 P j i).natAbs := by
    rw [show d1 P j i*d2 P k i = d1 P k i*d2 P j i by omega]
  rw [Int.natAbs_mul,Int.natAbs_mul] at e
  have ne' : ((i,j) : Nat × Nat) ≠ (i,k) := fun x => ne (congrArg Prod.snd x)
  rcases before_total g (s := (i,j)) (t := (i,k)) cj ck ne' with b | b
  · rcases b with b | ⟨_,b⟩
    · exact Nat.lt_irrefl _ b
    · have lt := (early_iff cj ck).mp b
      omega
  · rcases b with b | ⟨_,b⟩
    · exact Nat.lt_irrefl _ b
    · have lt := (early_iff ck cj).mp b
      omega

/-- Two affine factors, one of them constant or one row constant. -/
theorem blend {x y z w x' y' z' w' s t k : Int}
    (h : (x' = x ∧ w' = w) ∨ (z' = z ∧ y' = y) ∨ (x' = x ∧ z' = z) ∨ (y' = y ∧ w' = w)) :
    (k*(k*(s*x+t*x')))*(k*(k*(s*y+t*y'))) - (k*(k*(s*z+t*z')))*(k*(k*(s*w+t*w'))) =
      (k*k*k*k*(s+t))*(s*(x*y-z*w)+t*(x'*y'-z'*w')) := by
  rcases h with ⟨e,f⟩ | ⟨e,f⟩ | ⟨e,f⟩ | ⟨e,f⟩
  · rw [e,f]
    grind
  · rw [e,f]
    grind
  · rw [e,f]
    grind
  · rw [e,f]
    grind

theorem det_cycle (a b c : V3) : det b c a = det a b c := by
  simp only [det]
  grind

theorem lead_product (a b c w f : V3) :
    det c w a*det w f b - det w f a*det c w b = det c w f*det a b w := by
  have k := congrArg (fun q => det w f q) (meet_line a b c w)
  simp only [det_line] at k
  rw [det_back w f,Int.mul_zero,Int.add_zero,Int.neg_mul,det_cycle c w f] at k
  have c1 := Int.mul_comm (det c w b) (det w f a)
  have c2 := Int.mul_comm (det a b w) (det c w f)
  omega

/-- If edge k follows edge j, lead is a product. -/
theorem lead_next (P : Knot) {i j k : Nat} (e : (j+1) % P.length = k % P.length) :
    lead P i j k = d2 P j k*d2 P i j := by
  unfold lead d1 d2
  rw [same_vert P e]
  exact lead_product _ _ _ _ _

theorem opposite_of {p q w w' : Int} (same : (0 < w ∧ 0 < w') ∨ (w < 0 ∧ w' < 0))
    (h : (0 < p*w ∧ q*w' < 0) ∨ (p*w < 0 ∧ 0 < q*w')) :
    (0 < p ∧ q < 0) ∨ (p < 0 ∧ 0 < q) := by
  have c1 := Int.mul_comm p w
  have c2 := Int.mul_comm q w'
  rcases same with ⟨a,b⟩ | ⟨a,b⟩
  · have u := pos_scale a p
    have v := pos_scale b q
    rw [← c1] at u
    rw [← c2] at v
    omega
  · have u := pos_scale (show 0 < -w by omega) (-p)
    have v := pos_scale (show 0 < -w' by omega) (-q)
    rw [Int.neg_mul_neg,← c1] at u
    rw [Int.neg_mul_neg,← c2] at v
    omega

theorem lead_keep_next {P Q : Knot} {m i j k : Nat} (h : Slip P Q m) (cj : Crosses P i j)
    (ck : Crosses P i k) (ne : j ≠ k) (next : (j+1) % P.length = k % P.length) :
    ¬((0 < lead P i j k ∧ lead Q i j k < 0) ∨ (lead P i j k < 0 ∧ 0 < lead Q i j k)) := by
  intro flip
  have nextQ : (j+1) % Q.length = k % Q.length := by
    rw [h.len]
    exact next
  rw [lead_next P next,lead_next Q nextQ] at flip
  obtain ⟨hi,hj,p⟩ := (crosses_pat P i j).mp cj
  have same : (0 < d2 P i j ∧ 0 < d2 Q i j) ∨ (d2 P i j < 0 ∧ d2 Q i j < 0) := by
    rcases p with p | p
    · exact Or.inl ⟨p.2.1,(pat_keep h hi hj p).2.1⟩
    · exact Or.inr ⟨p.2.2.2,(pat_keep h hj hi p).2.2.2⟩
  obtain ⟨s,t,pos,z⟩ := root_of (opposite_of same flip)
  obtain ⟨R,g,lr,v⟩ := h.clear s t pos
  apply lead_ne g (cross_mid h pos lr v cj) (cross_mid h pos lr v ck) ne
  have nextR : (j+1) % R.length = k % R.length := by
    rw [lr]
    exact next
  rw [lead_next R nextR,(mid_d h v j k).2,z,Int.mul_zero,Int.mul_zero,Int.zero_mul]

theorem lead_keep {P Q : Knot} {m i j k : Nat} (h : Slip P Q m) (cj : Crosses P i j)
    (ck : Crosses P i k) (ne : j ≠ k) :
    ¬((0 < lead P i j k ∧ lead Q i j k < 0) ∨ (lead P i j k < 0 ∧ 0 < lead Q i j k)) := by
  have hj := cj.2.1
  have hk := ck.2.1
  obtain ⟨n1,n2,_,_⟩ := signs_nonzero ((crosses_sg P i j).mp cj).2.2
  obtain ⟨l1,l2,_,_⟩ := signs_nonzero ((crosses_sg P i k).mp ck).2.2
  obtain ⟨a1,a2,a3,a4⟩ := pat_apart n1 n2
  obtain ⟨b1,b2,b3,b4⟩ := pat_apart l1 l2
  have big := h.big
  have si := succ_apart (show 2 ≤ P.length by omega) i
  -- enough: one row or one column does not move
  have enough : ((d1 Q j i = d1 P j i ∧ d2 Q j i = d2 P j i) ∨
      (d1 Q k i = d1 P k i ∧ d2 Q k i = d2 P k i) ∨
      (d1 Q j i = d1 P j i ∧ d1 Q k i = d1 P k i) ∨
      (d2 Q k i = d2 P k i ∧ d2 Q j i = d2 P j i)) →
      ¬((0 < lead P i j k ∧ lead Q i j k < 0) ∨ (lead P i j k < 0 ∧ 0 < lead Q i j k)) := by
    intro fix flip
    obtain ⟨s,t,pos,z⟩ := root_of flip
    obtain ⟨R,g,lr,v⟩ := h.clear s t pos
    apply lead_ne g (cross_mid h pos lr v cj) (cross_mid h pos lr v ck) ne
    unfold lead at z ⊢
    rw [(mid_d h v j i).1,(mid_d h v j i).2,(mid_d h v k i).1,(mid_d h v k i).2,
      blend fix,z,Int.mul_zero]
  by_cases im : i % P.length = m
  · refine enough (Or.inr (Or.inr (Or.inr ⟨still h ?_ ?_ ?_,still h ?_ ?_ ?_⟩)))
    · exact fun e => b1 (im.trans e.symm)
    · exact fun e => b3 (im.trans e.symm)
    · exact fun e => si (e.trans im.symm)
    · exact fun e => a1 (im.trans e.symm)
    · exact fun e => a3 (im.trans e.symm)
    · exact fun e => si (e.trans im.symm)
  by_cases i1 : (i+1) % P.length = m
  · refine enough (Or.inr (Or.inr (Or.inl ⟨still h ?_ ?_ im,still h ?_ ?_ im⟩)))
    · exact fun e => a2 (i1.trans e.symm)
    · exact fun e => a4 (i1.trans e.symm)
    · exact fun e => b2 (i1.trans e.symm)
    · exact fun e => b4 (i1.trans e.symm)
  by_cases jm : j % P.length = m
  · by_cases km : k % P.length = m
    · exfalso
      rw [Nat.mod_eq_of_lt hj] at jm
      rw [Nat.mod_eq_of_lt hk] at km
      exact ne (jm.trans km.symm)
    by_cases k1 : (k+1) % P.length = m
    · have r := lead_keep_next h ck cj (Ne.symm ne) (k1.trans jm.symm)
      rw [lead_turn P i j k,lead_turn Q i j k] at r
      intro flip
      apply r
      omega
    · exact enough (Or.inr (Or.inl ⟨still h km k1 im,still h km k1 i1⟩))
  by_cases j1 : (j+1) % P.length = m
  · by_cases km : k % P.length = m
    · exact lead_keep_next h cj ck ne (j1.trans km.symm)
    by_cases k1 : (k+1) % P.length = m
    · exact absurd (succ_same hj hk (j1.trans k1.symm)) ne
    · exact enough (Or.inr (Or.inl ⟨still h km k1 im,still h km k1 i1⟩))
  · exact enough (Or.inl ⟨still h jm j1 im,still h jm j1 i1⟩)

/-! ## 7. The motion -/

theorem slip_twin {P Q : Knot} {m : Nat} (gq : Generic Q) (h : Slip P Q m) :
    Twin P Q (fun a _ => a) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro a b c
    exact cross_keep h c
  · intro a b o
    exact over_keep gq h o
  · intro a b c
    obtain ⟨ha,hb,p⟩ := (crosses_pat P a b).mp c
    show 0 < d2 Q a b ↔ 0 < d2 P a b
    rcases p with p | p
    · exact ⟨fun _ => p.2.1,fun _ => (pat_keep h ha hb p).2.1⟩
    · have u := p.2.2.2
      have v := (pat_keep h hb ha p).2.2.2
      constructor <;> intro _ <;> omega
  · intro a b c e _ _ x y
    exact ⟨x,y⟩
  · intro x y c
    exact ⟨x,y,cross_keep (slip_back h) c,rfl,rfl⟩

theorem slip_same {P Q : Knot} {m : Nat} {d e : Diagram} (gp : Generic P)
    (gq : Generic Q) (h : Slip P Q m) (r : Reads P d) (r' : Reads Q e) : Same d e := by
  refine twin_reads gp gq (slip_twin gq h) ?_ r r'
  intro s u cs cu b
  rcases b with b | ⟨b,k⟩
  · exact Or.inl b
  · refine Or.inr ⟨b,?_⟩
    show Earlier Q s.1 s.2 u.2
    rw [← b] at cu
    by_cases ne : s.2 = u.2
    · exfalso
      rw [← ne] at k
      exact Nat.lt_irrefl _ ((early_iff cs cs).mp k)
    have no := lead_keep h cs cu ne
    have nz := lead_ne gq (cross_keep h cs) (cross_keep h cu) ne
    refine early_carry cs cu (cross_keep h cs) (cross_keep h cu) (pat_keep h cs.1 cs.2.1)
      (pat_keep h cs.2.1 cs.1) (pat_keep h cu.1 cu.2.1) (pat_keep h cu.2.1 cu.1) ?_ ?_ k
    · intro x
      omega
    · intro x
      omega

/-! ## 8. Lists -/

theorem pick (A B : List V3) (u : V3) (r : Nat) :
    (A ++ u :: B)[r]?.getD ⟨0,0,0⟩ = if r < A.length then A[r]?.getD ⟨0,0,0⟩
      else if r = A.length then u else B[r-(A.length+1)]?.getD ⟨0,0,0⟩ := by
  by_cases h : r < A.length
  · rw [ite_eq_left h,List.getElem?_append_left h]
  · rw [ite_eq_right h,List.getElem?_append_right (show A.length ≤ r by omega)]
    by_cases e : r = A.length
    · rw [ite_eq_left e,e,Nat.sub_self] <;> rfl
    · rw [ite_eq_right e,show r-A.length = (r-(A.length+1))+1 by omega,
        List.getElem?_cons_succ]

theorem pick_scaled (n : Nat) (A : List V3) (r : Nat) :
    (scaled n A)[r]?.getD ⟨0,0,0⟩ = smul (n : Int) (A[r]?.getD ⟨0,0,0⟩) := by
  unfold scaled
  rw [List.getElem?_map]
  cases A[r]? with
  | none =>
    show (⟨0,0,0⟩ : V3) = smul (n : Int) ⟨0,0,0⟩
    simp [smul]
  | some a => rfl

theorem length_scaled (n : Nat) (A : List V3) : (scaled n A).length = A.length := by
  simp [scaled]

theorem slide_slip (A B : Knot) (u v : V3) (gp : Generic (A ++ u :: B))
    (clear : ∀ s t : Nat, 0 < s+t →
      Generic (scaled (s+t) A ++ mix s t u v :: scaled (s+t) B)) :
    Slip (A ++ u :: B) (A ++ v :: B) A.length := by
  have lu : (A ++ u :: B).length = A.length+(B.length+1) := by
    rw [List.length_append,List.length_cons]
  have lv : (A ++ v :: B).length = A.length+(B.length+1) := by
    rw [List.length_append,List.length_cons]
  refine ⟨by omega,gp.enough,?_,?_⟩
  · intro k hk
    unfold vert
    rw [lu] at hk ⊢
    rw [lv]
    generalize k % (A.length+(B.length+1)) = r at hk ⊢
    rw [pick,pick,ite_eq_right hk,ite_eq_right hk]
  · intro s t pos
    have lr : (scaled (s+t) A ++ mix s t u v :: scaled (s+t) B).length =
        A.length+(B.length+1) := by
      rw [List.length_append,List.length_cons,length_scaled,length_scaled]
    refine ⟨_,clear s t pos,by omega,?_⟩
    intro k
    unfold vert
    rw [lu,lv,lr]
    generalize k % (A.length+(B.length+1)) = r
    rw [pick,pick,pick,length_scaled,pick_scaled,pick_scaled]
    have cast : ((s+t : Nat) : Int) = (s : Int)+(t : Int) := by omega
    by_cases h : r < A.length
    · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h,line_same,cast]
    · rw [ite_eq_right h,ite_eq_right h,ite_eq_right h]
      by_cases e : r = A.length
      · rw [ite_eq_left e,ite_eq_left e,ite_eq_left e]
        exact mix_line s t u v
      · rw [ite_eq_right e,ite_eq_right e,ite_eq_right e,line_same,cast]

theorem slide_same {A B : Knot} {u v : V3} {d e : Diagram}
    (gp : Generic (A ++ u :: B)) (gq : Generic (A ++ v :: B))
    (clear : ∀ s t : Nat, 0 < s+t →
      Generic (scaled (s+t) A ++ mix s t u v :: scaled (s+t) B))
    (r : Reads (A ++ u :: B) d) (r' : Reads (A ++ v :: B) e) : Same d e :=
  slip_same gp gq (slide_slip A B u v gp clear) r r'

#print axioms pat_keep
#print axioms over_keep
#print axioms lead_keep
#print axioms slide_same
end KT84.Actual
