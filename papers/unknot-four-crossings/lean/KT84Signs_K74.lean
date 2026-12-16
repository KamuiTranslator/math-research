import KT84Actual_K72

/- KT03 R15 K74. crossing_signs: the point-level definition of a
   crossing in G72 is equivalent to four strict determinant signs.
   No regularity of the whole polygon is needed. -/
namespace KT84.Actual
set_option maxHeartbeats 4000000

def line (s t : Int) (a b : V3) : V3 := plus (smul s a) (smul t b)

theorem mix_line (s t : Nat) (a b : V3) : mix s t a b = line (s : Int) (t : Int) a b := rfl

theorem det_line (a b c d : V3) (s t : Int) :
    det a b (line s t c d) = s*det a b c + t*det a b d := by
  simp only [det,line,plus,smul]
  grind

theorem det_own (a b : V3) (s t : Int) : det a b (line s t a b) = 0 := by
  simp only [det,line,plus,smul]
  grind

theorem det_head (a b d : V3) (s t : Int) :
    det (line s t a b) b d = s*det a b d := by
  simp only [det,line,plus,smul]
  grind

theorem det_tail (c d b : V3) (u v : Int) :
    det (line u v c d) b d = -(u*det c d b) := by
  simp only [det,line,plus,smul]
  grind

/-- The two expressions of the common ray of the planes ab and cd. -/
theorem meet_line (a b c d : V3) :
    line (-det c d b) (det c d a) a b = line (det a b d) (-det a b c) c d := by
  simp only [det,line,plus,smul,V3.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> grind

theorem meet_neg (a b c d : V3) :
    line (det c d b) (-det c d a) a b = line (-det a b d) (det a b c) c d := by
  simp only [det,line,plus,smul,V3.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> grind

theorem opposite {u v x y : Int} (hu : 0 < u) (hv : 0 < v) (e : u*x+v*y = 0) :
    (0 < y → x < 0) ∧ (y < 0 → 0 < x) := by
  constructor
  · intro hy
    apply Int.not_le.mp
    intro hx
    have p := Int.mul_nonneg (Int.le_of_lt hu) hx
    have q := Int.mul_pos hv hy
    omega
  · intro hy
    apply Int.not_le.mp
    intro hx
    have p := Int.mul_nonneg (Int.le_of_lt hu) (show 0 ≤ -x by omega)
    have q := Int.mul_pos hv (show 0 < -y by omega)
    rw [Int.mul_neg] at p q
    omega

def Signs (a b c d : V3) : Prop :=
  (det a b c < 0 ∧ 0 < det a b d ∧ 0 < det c d a ∧ det c d b < 0) ∨
  (0 < det a b c ∧ det a b d < 0 ∧ det c d a < 0 ∧ 0 < det c d b)

theorem signs_of {a b c d : V3} {s t u v : Int} (hs : 0 < s) (ht : 0 < t)
    (hu : 0 < u) (hv : 0 < v) (h : line s t a b = line u v c d)
    (wide : det a b d ≠ 0) : Signs a b c d := by
  have e1 : u*det a b c + v*det a b d = 0 := by
    rw [← det_line,← h]
    exact det_own a b s t
  have e2 : s*det c d a + t*det c d b = 0 := by
    rw [← det_line,h]
    exact det_own c d u v
  have e3 : s*det a b d + u*det c d b = 0 := by
    have k := congrArg (fun w => det w b d) h
    simp only [det_head,det_tail] at k
    omega
  have o1 := opposite hu hv e1
  have o2 := opposite hs ht e2
  have o3 := opposite hu hs (x := det c d b) (y := det a b d) (by omega)
  rcases Int.lt_or_gt_of_ne wide with n | n
  · have w := o3.2 n
    exact Or.inr ⟨o1.2 n,n,o2.1 w,w⟩
  · have w := o3.1 n
    exact Or.inl ⟨o1.1 n,n,o2.2 w,w⟩

theorem of_signs {a b c d : V3} (h : Signs a b c d) :
    ∃ s t u v : Nat, 0 < s ∧ 0 < t ∧ 0 < u ∧ 0 < v ∧ mix s t a b = mix u v c d := by
  rcases h with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩
  · refine ⟨(-det c d b).toNat,(det c d a).toNat,(det a b d).toNat,(-det a b c).toNat,
      by omega,by omega,by omega,by omega,?_⟩
    rw [mix_line,mix_line,Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega),
      Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega)]
    exact meet_line a b c d
  · refine ⟨(det c d b).toNat,(-det c d a).toNat,(-det a b d).toNat,(det a b c).toNat,
      by omega,by omega,by omega,by omega,?_⟩
    rw [mix_line,mix_line,Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega),
      Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega)]
    exact meet_neg a b c d

theorem crossing_signs (P : Knot) (i j : Nat) :
    Crosses P i j ↔ i < P.length ∧ j < P.length ∧
      Signs (vert P i) (vert P (i+1)) (vert P j) (vert P (j+1)) := by
  constructor
  · intro h
    obtain ⟨hi,hj,⟨s,t,u,v,hs,ht,hu,hv,e⟩,w⟩ := h
    refine ⟨hi,hj,?_⟩
    unfold Hit at e
    rw [mix_line,mix_line] at e
    exact signs_of (by omega) (by omega) (by omega) (by omega) e w
  · intro h
    obtain ⟨hi,hj,g⟩ := h
    refine ⟨hi,hj,of_signs g,?_⟩
    rcases g with g | g
    · have := g.2.1
      omega
    · have := g.2.1
      omega

theorem crosses_symm {P : Knot} {i j : Nat} (h : Crosses P i j) : Crosses P j i := by
  rw [crossing_signs] at h ⊢
  obtain ⟨hi,hj,g⟩ := h
  refine ⟨hj,hi,?_⟩
  rcases g with ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩
  · exact Or.inr ⟨c,d,a,b⟩
  · exact Or.inl ⟨c,d,a,b⟩

#print axioms det_line
#print axioms meet_line
#print axioms signs_of
#print axioms of_signs
#print axioms crossing_signs
#print axioms crosses_symm
end KT84.Actual
