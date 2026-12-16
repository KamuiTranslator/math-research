import LensArc

/- TwoFace, part 2. The trip of Q is the trip of P with two blocks of two
   new visits put in. The places are those of K101 at a point of the bent
   edge and at a point of the foreign edge between the two crossings. -/
namespace KT84.FaceII
open H7.Raw H7.Raw.Local KT84.Surface KT84.Actual
set_option maxHeartbeats 4000000

/-! ## Sorted lists -/

/-- A sorted list, cut by a condition that holds first and then fails. -/
theorem front {α : Type} {r : α → α → Prop} {q : α → Bool} {l : List α}
    (p : l.Pairwise r)
    (down : ∀ x, x ∈ l → ∀ y, y ∈ l → r x y → q y = true → q x = true) :
    l = l.filter q ++ l.filter (fun x => !q x) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    obtain ⟨ha,pt⟩ := List.pairwise_cons.mp p
    have tail := ih pt (fun x hx y hy => down x (List.mem_cons_of_mem _ hx) y
      (List.mem_cons_of_mem _ hy))
    by_cases h : q a = true
    · have e1 : (a::t).filter q = a::t.filter q := List.filter_cons_of_pos h
      have e2 : (a::t).filter (fun x => !q x) = t.filter (fun x => !q x) :=
        List.filter_cons_of_neg (by simp [h])
      rw [e1,e2,List.cons_append,← tail]
    · have none : ∀ y, y ∈ t → ¬q y = true := fun y hy k =>
        h (down a (List.mem_cons.mpr (Or.inl rfl)) y (List.mem_cons_of_mem _ hy) (ha y hy) k)
      have e1 : (a::t).filter q = [] := by
        refine List.filter_eq_nil_iff.mpr ?_
        intro y hy
        rcases List.mem_cons.mp hy with e | e
        · rw [e]
          exact h
        · exact none y e
      have e2 : (a::t).filter (fun x => !q x) = a::t := by
        refine List.filter_eq_self.mpr ?_
        intro y hy
        rcases List.mem_cons.mp hy with e | e
        · rw [e]
          simp [h]
        · simp [none y e]
      rw [e1,e2,List.nil_append]

theorem weave {α : Type} {r : α → α → Prop} {A B C F G : List α}
    (s : (A ++ (B ++ C)).Pairwise r) (hf : F.Pairwise r) (hg : G.Pairwise r)
    (af : ∀ a, a ∈ A → ∀ x, x ∈ F → r a x) (fb : ∀ x, x ∈ F → ∀ b, b ∈ B ++ C → r x b)
    (ag : ∀ a, a ∈ A → ∀ y, y ∈ G → r a y) (bg : ∀ b, b ∈ B → ∀ y, y ∈ G → r b y)
    (gc : ∀ y, y ∈ G → ∀ c, c ∈ C → r y c) (fg : ∀ x, x ∈ F → ∀ y, y ∈ G → r x y) :
    (A ++ (F ++ (B ++ (G ++ C)))).Pairwise r := by
  obtain ⟨sA,sBC,abc⟩ := List.pairwise_append.mp s
  obtain ⟨sB,sC,bc⟩ := List.pairwise_append.mp sBC
  refine List.pairwise_append.mpr ⟨sA,List.pairwise_append.mpr ⟨hf,
    List.pairwise_append.mpr ⟨sB,List.pairwise_append.mpr ⟨hg,sC,gc⟩,?_⟩,?_⟩,?_⟩
  · intro b hb x hx
    rcases List.mem_append.mp hx with h | h
    · exact bg b hb x h
    · exact bc b hb x h
  · intro a ha x hx
    rcases List.mem_append.mp hx with h | h
    · exact fb a ha x (List.mem_append_left _ h)
    · rcases List.mem_append.mp h with h | h
      · exact fg a ha x h
      · exact fb a ha x (List.mem_append_right _ h)
  · intro a ha x hx
    rcases List.mem_append.mp hx with h | h
    · exact af a ha x h
    · rcases List.mem_append.mp h with h | h
      · exact abc a ha x (List.mem_append_left _ h)
      · rcases List.mem_append.mp h with h | h
        · exact ag a ha x h
        · exact abc a ha x (List.mem_append_right _ h)

/-- Two blocks put into a sorted list at the ends of two conditions. -/
theorem blocks {α β : Type} {r : α → α → Prop} {R : β → β → Prop} {t : List α}
    {T : List β} {φ : α → β} {q1 q2 : α → Bool} {F G : List β}
    (st : t.Pairwise r) (sT : T.Pairwise R) (nT : T.Nodup)
    (down1 : ∀ x, x ∈ t → ∀ y, y ∈ t → r x y → q1 y = true → q1 x = true)
    (down2 : ∀ x, x ∈ t → ∀ y, y ∈ t → r x y → q2 y = true → q2 x = true)
    (sub : ∀ x, x ∈ t → q1 x = true → q2 x = true)
    (up : ∀ x, x ∈ t → ∀ y, y ∈ t → r x y → R (φ x) (φ y))
    (f1 : ∀ x, x ∈ t → q1 x = true → ∀ z, z ∈ F → R (φ x) z)
    (f2 : ∀ x, x ∈ t → q1 x = false → ∀ z, z ∈ F → R z (φ x))
    (g1 : ∀ x, x ∈ t → q2 x = true → ∀ z, z ∈ G → R (φ x) z)
    (g2 : ∀ x, x ∈ t → q2 x = false → ∀ z, z ∈ G → R z (φ x))
    (sF : F.Pairwise R) (sG : G.Pairwise R) (fg : ∀ x, x ∈ F → ∀ y, y ∈ G → R x y)
    (mem : ∀ z, z ∈ T ↔ z ∈ t.map φ ∨ z ∈ F ∨ z ∈ G)
    (asym : ∀ x, x ∈ T → ∀ y, y ∈ T → R x y → ¬R y x) :
    ∃ A B C, t = A ++ (B ++ C) ∧ A.length = (t.filter q1).length ∧
      A.length+B.length = (t.filter q2).length ∧
      T = A.map φ ++ (F ++ (B.map φ ++ (G ++ C.map φ))) := by
  have c2 := front st down2
  have s2 : (t.filter q2).Pairwise r := List.Pairwise.filter q2 st
  have in2 : ∀ {x}, x ∈ t.filter q2 → x ∈ t ∧ q2 x = true := fun h => List.mem_filter.mp h
  have c1 := front s2 (q := q1) (fun x hx y hy => down1 x (in2 hx).1 y (in2 hy).1)
  have e1 : (t.filter q2).filter q1 = t.filter q1 := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro x hx
    show (q1 x && q2 x) = q1 x
    cases h : q1 x with
    | false => rfl
    | true => rw [sub x hx h] <;> rfl
  obtain ⟨A,hA⟩ : ∃ A, (t.filter q2).filter q1 = A := ⟨_,rfl⟩
  obtain ⟨B,hB⟩ : ∃ B, (t.filter q2).filter (fun x => !q1 x) = B := ⟨_,rfl⟩
  obtain ⟨C,hC⟩ : ∃ C, t.filter (fun x => !q2 x) = C := ⟨_,rfl⟩
  have mA : ∀ x, x ∈ A → x ∈ t ∧ q2 x = true ∧ q1 x = true := by
    intro x hx
    rw [← hA] at hx
    obtain ⟨h,k⟩ := List.mem_filter.mp hx
    exact ⟨(in2 h).1,(in2 h).2,k⟩
  have mB : ∀ x, x ∈ B → x ∈ t ∧ q2 x = true ∧ q1 x = false := by
    intro x hx
    rw [← hB] at hx
    obtain ⟨h,k⟩ := List.mem_filter.mp hx
    exact ⟨(in2 h).1,(in2 h).2,by simpa using k⟩
  have mC : ∀ x, x ∈ C → x ∈ t ∧ q2 x = false ∧ q1 x = false := by
    intro x hx
    rw [← hC] at hx
    obtain ⟨h,k⟩ := List.mem_filter.mp hx
    have k2 : q2 x = false := by simpa using k
    refine ⟨h,k2,?_⟩
    cases z : q1 x with
    | false => rfl
    | true =>
      have w := sub x h z
      rw [k2] at w
      cases w
  rw [hA,hB] at c1
  have whole : t = A ++ (B ++ C) := by
    rw [← List.append_assoc,← c1,← hC]
    exact c2
  have im : ∀ {X : List α} {z : β}, z ∈ X.map φ → ∃ x, x ∈ X ∧ φ x = z := fun h =>
    List.mem_map.mp h
  refine ⟨A,B,C,whole,by rw [← e1,hA],?_,?_⟩
  · have k := congrArg List.length c1
    rw [List.length_append] at k
    exact k.symm
  · have sorted : (A.map φ ++ (B.map φ ++ C.map φ)).Pairwise R := by
      rw [← List.map_append,← List.map_append,← whole]
      exact map_sorted st up
    have all : (A.map φ ++ (F ++ (B.map φ ++ (G ++ C.map φ)))).Pairwise R := by
      refine weave sorted sF sG ?_ ?_ ?_ ?_ ?_ fg
      · intro a ha z hz
        obtain ⟨x,hx,e⟩ := im ha
        rw [← e]
        exact f1 x (mA x hx).1 (mA x hx).2.2 z hz
      · intro z hz b hb
        rcases List.mem_append.mp hb with h | h
        · obtain ⟨x,hx,e⟩ := im h
          rw [← e]
          exact f2 x (mB x hx).1 (mB x hx).2.2 z hz
        · obtain ⟨x,hx,e⟩ := im h
          rw [← e]
          exact f2 x (mC x hx).1 (mC x hx).2.2 z hz
      · intro a ha z hz
        obtain ⟨x,hx,e⟩ := im ha
        rw [← e]
        exact g1 x (mA x hx).1 (mA x hx).2.1 z hz
      · intro a ha z hz
        obtain ⟨x,hx,e⟩ := im ha
        rw [← e]
        exact g1 x (mB x hx).1 (mB x hx).2.1 z hz
      · intro z hz a ha
        obtain ⟨x,hx,e⟩ := im ha
        rw [← e]
        exact g2 x (mC x hx).1 (mC x hx).2.1 z hz
    have same : ∀ z, z ∈ T ↔ z ∈ A.map φ ++ (F ++ (B.map φ ++ (G ++ C.map φ))) := by
      intro z
      rw [mem z,whole,List.map_append,List.map_append]
      simp only [List.mem_append]
      constructor
      · rintro ((h | h | h) | h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · rintro (h | h | h | h | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr h)
        · exact Or.inl (Or.inr (Or.inr h))
    have nodup : (A.map φ ++ (F ++ (B.map φ ++ (G ++ C.map φ)))).Nodup := by
      refine List.Pairwise.imp_of_mem ?_ all
      intro x y hx hy h e
      rw [← e] at h
      exact asym x ((same x).mpr hx) x ((same x).mpr hx) h h
    exact sorted_unique nT nodup sT all same asym

/-! ## Points on an edge -/

theorem ratio_hits {P : Knot} {i k a b c e a' b' c' e' : Nat} (cr : Crosses P i k)
    (pos : 0 < a+b) (pos' : 0 < a'+b') (h : Hit P i k a b c e) (h' : Hit P i k a' b' c' e') :
    0 < a ∧ 0 < a' ∧ a*b' = a'*b := by
  obtain ⟨pa,_,x⟩ := balance cr pos h
  obtain ⟨pa',_,y⟩ := balance cr pos' h'
  have n := (signs_nonzero ((crosses_sg P i k).mp cr).2.2).2.2.2
  have pB : 0 < (d2 P k i).natAbs := by omega
  refine ⟨pa,pa',Nat.eq_of_mul_eq_mul_right pB ?_⟩
  calc (a*b')*(d2 P k i).natAbs = a*(b'*(d2 P k i).natAbs) := Nat.mul_assoc _ _ _
    _ = a*(a'*(d1 P k i).natAbs) := by rw [y]
    _ = a'*(a*(d1 P k i).natAbs) := by ac_rfl
    _ = a'*(b*(d2 P k i).natAbs) := by rw [x]
    _ = (a'*b)*(d2 P k i).natAbs := (Nat.mul_assoc _ _ _).symm

/-- b/a < B/A does not depend on the representative (a,b). -/
theorem slope {a b a' b' A B : Nat} (pa : 0 < a) (pa' : 0 < a') (e : a*b' = a'*b)
    (h : b*A < B*a) : b'*A < B*a' := by
  have k : a*(b'*A) < a*(B*a') := by
    calc a*(b'*A) = (a*b')*A := by ac_rfl
      _ = a'*(b*A) := by rw [e] <;> ac_rfl
      _ < a'*(B*a) := Nat.mul_lt_mul_of_pos_left h pa'
      _ = a*(B*a') := by ac_rfl
  exact Nat.lt_of_mul_lt_mul_left k

theorem early_at {P : Knot} {i j k a b c e a' b' c' e' : Nat} (cj : Crosses P i j)
    (ck : Crosses P i k) (pos : 0 < a+b) (pos' : 0 < a'+b') (h : Hit P i j a b c e)
    (h' : Hit P i k a' b' c' e') : Earlier P i j k ↔ b*a' < b'*a := by
  obtain ⟨pa,_,x⟩ := balance cj pos h
  obtain ⟨pa',_,y⟩ := balance ck pos' h'
  have nj := (signs_nonzero ((crosses_sg P i j).mp cj).2.2).2.2.2
  have nk := (signs_nonzero ((crosses_sg P i k).mp ck).2.2).2.2.2
  exact (early_iff cj ck).trans
    (KT84.Actual.compare pa pa' (by omega) (by omega) x y).symm

theorem ahead_at {P : Knot} {i k a b c e A B : Nat} (cr : Crosses P i k) (pos : 0 < a+b)
    (h : Hit P i k a b c e) : Ahead P i A B (i,k) ↔ b*A < B*a := by
  constructor
  · rintro ⟨_,z | ⟨_,a',b',c',e',pos',h',lt⟩⟩
    · have z' : i < i := z
      omega
    · obtain ⟨p,p',q⟩ := ratio_hits cr pos' pos h' h
      exact slope p p' q lt
  · intro lt
    exact ⟨cr,Or.inr ⟨rfl,a,b,c,e,pos,h,lt⟩⟩

theorem slope_chain {a b a' b' A B : Nat} (pa : 0 < a) (pa' : 0 < a') (h : b*a' < b'*a)
    (k : b'*A < B*a') : b*A < B*a := by
  have l : a'*(b*A) ≤ a*(b'*A) := by
    calc a'*(b*A) = (b*a')*A := by ac_rfl
      _ ≤ (b'*a)*A := Nat.mul_le_mul_right A (Nat.le_of_lt h)
      _ = a*(b'*A) := by ac_rfl
  have m : a*(b'*A) < a*(B*a') := Nat.mul_lt_mul_of_pos_left k pa
  have e : a*(B*a') = a'*(B*a) := by ac_rfl
  rw [e] at m
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt l m)

theorem ahead_down {P : Knot} {i A B : Nat} {s u : Nat × Nat} (cs : Crosses P s.1 s.2)
    (cu : Crosses P u.1 u.2) (h : Before P s u) (k : Ahead P i A B u) : Ahead P i A B s := by
  obtain ⟨j,x⟩ := s
  obtain ⟨j',y⟩ := u
  have cs : Crosses P j x := cs
  have cu : Crosses P j' y := cu
  have order : j < j' ∨ (j = j' ∧ Earlier P j x y) := h
  rcases order with low | ⟨e,early⟩
  · refine ⟨cs,Or.inl ?_⟩
    rcases k.2 with z | ⟨z,_⟩
    · have z' : j' < i := z
      show j < i
      omega
    · have z' : j' = i := z
      show j < i
      omega
  · subst e
    by_cases z : j = i
    · subst z
      obtain ⟨_,_,⟨a,b,c,d,pa,pb,_,_,q⟩,_⟩ := id cs
      obtain ⟨_,_,⟨a',b',c',d',pa',pb',_,_,q'⟩,_⟩ := id cu
      have l := (early_at cs cu (by omega) (by omega) q q').mp early
      have m := (ahead_at cu (by omega) q').mp k
      exact (ahead_at cs (by omega) q).mpr (slope_chain pa pa' l m)
    · rcases k.2 with w | ⟨w,_⟩
      · exact ⟨cs,Or.inl w⟩
      · exact absurd w z

open Classical in
noncomputable def aheadB (P : Knot) (i A B : Nat) (s : Nat × Nat) : Bool :=
  decide (Ahead P i A B s)

theorem aheadB_iff (P : Knot) (i A B : Nat) (s : Nat × Nat) :
    aheadB P i A B s = true ↔ Ahead P i A B s := by
  unfold aheadB
  exact ⟨fun h => @of_decide_eq_true _ (Classical.propDecidable _) h,
    fun h => @decide_eq_true _ (Classical.propDecidable _) h⟩

open Classical in
/-- place counts the visits of the trip. -/
theorem place_trip {P : Knot} {d : Diagram} {t : List (Nat × Nat)} {n : Nat → Nat → Nat}
    (l : Log P d t n) (i A B : Nat) :
    place P i A B = (t.filter (aheadB P i A B)).length := by
  have pairs : ((List.range P.length).flatMap
      (fun k => (List.range P.length).map (fun j => (k,j)))).Nodup := by
    refine List.pairwise_flatMap.mpr ⟨?_,?_⟩
    · intro k _
      apply map_nodup List.nodup_range
      intro a _ b _ e
      exact congrArg Prod.snd e
    · refine List.Pairwise.imp ?_ (List.nodup_range : (List.range P.length).Nodup)
      intro a b ne x hx y hy e
      obtain ⟨j,_,e1⟩ := List.mem_map.mp hx
      obtain ⟨k,_,e2⟩ := List.mem_map.mp hy
      apply ne
      rw [← e1,← e2] at e
      exact congrArg Prod.fst e
  have inAll : ∀ s : Nat × Nat, s.1 < P.length → s.2 < P.length →
      s ∈ (List.range P.length).flatMap
        (fun k => (List.range P.length).map (fun j => (k,j))) := by
    intro s a b
    exact List.mem_flatMap.mpr ⟨s.1,List.mem_range.mpr a,
      List.mem_map.mpr ⟨s.2,List.mem_range.mpr b,rfl⟩⟩
  unfold place
  rw [List.countP_eq_length_filter]
  apply Nat.le_antisymm
  · refine fits (filter_nodup _ pairs) ?_
    intro s hs
    obtain ⟨_,b⟩ := List.mem_filter.mp hs
    have b' : Ahead P i A B s := @of_decide_eq_true _ (Classical.propDecidable _) b
    exact List.mem_filter.mpr ⟨(l.mem s).mpr b'.1,(aheadB_iff P i A B s).mpr b'⟩
  · refine fits (filter_nodup _ l.nodup) ?_
    intro s hs
    obtain ⟨a,b⟩ := List.mem_filter.mp hs
    have cr := (l.mem s).mp a
    have b' := (aheadB_iff P i A B s).mp b
    exact List.mem_filter.mpr ⟨inAll s cr.1 cr.2.1,
      @decide_eq_true _ (Classical.propDecidable _) b'⟩

/-! ## Names -/

def unmoved (i k : Nat) : Nat := if k < i then k else k-1

theorem unmoved_moved {i j : Nat} (ne : j ≠ i) : unmoved i (moved i j) = j := by
  unfold unmoved moved
  by_cases h : j < i
  · rw [ite_eq_left h,ite_eq_left h]
  · rw [ite_eq_right h,ite_eq_right (show ¬j+1 < i by omega)] <;> omega

def label (n : Nat → Nat → Nat) (N i : Nat) (s : Nat × Nat) : Nat :=
  if s.1 = i ∨ s.2 = i then N+1
  else if s.1 = i+1 ∨ s.2 = i+1 then N+2
  else n (unmoved i s.1) (unmoved i s.2)

theorem label_old {n : Nat → Nat → Nat} {N i : Nat} {s : Nat × Nat} (h1 : s.1 ≠ i)
    (h2 : s.2 ≠ i) : label n N i (raised i s) = n s.1 s.2 := by
  have a := moved_ne h1
  have b := moved_ne h2
  unfold label
  rw [ite_eq_right (show ¬((raised i s).1 = i ∨ (raised i s).2 = i) from
      fun z => z.elim a.1 b.1),
    ite_eq_right (show ¬((raised i s).1 = i+1 ∨ (raised i s).2 = i+1) from
      fun z => z.elim a.2 b.2)]
  show n (unmoved i (moved i s.1)) (unmoved i (moved i s.2)) = n s.1 s.2
  rw [unmoved_moved h1,unmoved_moved h2]

theorem label_one {n : Nat → Nat → Nat} {N i : Nat} {s : Nat × Nat}
    (h : s.1 = i ∨ s.2 = i) : label n N i s = N+1 := by
  unfold label
  rw [ite_eq_left h]

theorem label_two {n : Nat → Nat → Nat} {N i : Nat} {s : Nat × Nat}
    (no : ¬(s.1 = i ∨ s.2 = i)) (h : s.1 = i+1 ∨ s.2 = i+1) : label n N i s = N+2 := by
  unfold label
  rw [ite_eq_right no,ite_eq_left h]

theorem label_swap {n : Nat → Nat → Nat} (sym : ∀ a b, n a b = n b a) (N i a b : Nat) :
    label n N i (a,b) = label n N i (b,a) := by
  unfold label
  by_cases h : a = i ∨ b = i
  · rw [ite_eq_left h,ite_eq_left (show b = i ∨ a = i from h.symm)]
  · rw [ite_eq_right h,ite_eq_right (show ¬(b = i ∨ a = i) from fun z => h z.symm)]
    by_cases k : a = i+1 ∨ b = i+1
    · rw [ite_eq_left k,ite_eq_left (show b = i+1 ∨ a = i+1 from k.symm)]
    · rw [ite_eq_right k,ite_eq_right (show ¬(b = i+1 ∨ a = i+1) from fun z => k z.symm)]
      exact sym _ _

#print axioms blocks
#print axioms place_trip
end KT84.FaceII
