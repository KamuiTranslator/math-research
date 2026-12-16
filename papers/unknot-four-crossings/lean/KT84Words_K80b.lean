import KT84Check_K76

/- KT03 R18 K80b. count of K72 decides classically, K76 has its own test;
   reading_size now names the classical one.

   A reading is the list of crossings in travel order,
   spelled with any names. Three obligations of K72 and K75b follow:
   the size, the uniqueness up to Same, and the label and sign ranges. -/
namespace KT84.Actual
open H7.Raw H7.Raw.Local KT84.Surface
set_option maxHeartbeats 4000000

/-! ## Finite lists -/

theorem sorted_unique {α : Type} {r : α → α → Prop} {l m : List α}
    (nl : l.Nodup) (nm : m.Nodup) (sl : l.Pairwise r) (sm : m.Pairwise r)
    (same : ∀ x, x ∈ l ↔ x ∈ m)
    (asym : ∀ x, x ∈ l → ∀ y, y ∈ l → r x y → ¬r y x) : l = m := by
  induction l generalizing m with
  | nil =>
    cases m with
    | nil => rfl
    | cons b u =>
      have h := (same b).mpr (by simp)
      simp at h
  | cons a t ih =>
    cases m with
    | nil =>
      have h := (same a).mp (by simp)
      simp at h
    | cons b u =>
      have na := List.nodup_cons.mp nl
      have nb := List.nodup_cons.mp nm
      have sa := List.pairwise_cons.mp sl
      have sb := List.pairwise_cons.mp sm
      have eq : a = b := by
        by_cases h : a = b
        · exact h
        exfalso
        have h1 : a ∈ u := by
          rcases List.mem_cons.mp ((same a).mp (by simp)) with k | k
          · exact absurd k h
          · exact k
        have h2 : b ∈ t := by
          rcases List.mem_cons.mp ((same b).mpr (by simp)) with k | k
          · exact absurd k.symm h
          · exact k
        exact asym a (by simp) b (List.mem_cons_of_mem _ h2) (sa.1 b h2) (sb.1 a h1)
      subst eq
      have tl : t = u := by
        refine ih (m := u) na.2 nb.2 sa.2 sb.2 ?_ ?_
        · intro x
          constructor
          · intro hx
            rcases List.mem_cons.mp ((same x).mp (List.mem_cons_of_mem _ hx)) with k | k
            · rw [k] at hx
              exact absurd hx na.1
            · exact k
          · intro hx
            rcases List.mem_cons.mp ((same x).mpr (List.mem_cons_of_mem _ hx)) with k | k
            · rw [k] at hx
              exact absurd hx nb.1
            · exact k
        · intro x hx y hy
          exact asym x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
      rw [tl]

theorem fits {α : Type} [DecidableEq α] {l m : List α} (nl : l.Nodup)
    (sub : ∀ x, x ∈ l → x ∈ m) : l.length ≤ m.length := by
  induction l generalizing m with
  | nil => simp
  | cons a t ih =>
    have na := List.nodup_cons.mp nl
    have ma : a ∈ m := sub a (by simp)
    have k : t.length ≤ (m.erase a).length := by
      refine ih (m := m.erase a) na.2 ?_
      intro x hx
      have ne : x ≠ a := by
        intro z
        rw [z] at hx
        exact na.1 hx
      exact (List.mem_erase_of_ne ne).mpr (sub x (List.mem_cons_of_mem _ hx))
    rw [List.length_erase_of_mem ma] at k
    have p := List.length_pos_of_mem ma
    simp only [List.length_cons]
    omega

theorem map_nodup {α β : Type} {f : α → β} {l : List α} (n : l.Nodup)
    (inj : ∀ a, a ∈ l → ∀ b, b ∈ l → f a = f b → a = b) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have h := List.nodup_cons.mp n
    rw [List.map_cons]
    refine List.nodup_cons.mpr ⟨?_,ih h.2 (fun x hx y hy =>
      inj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
    intro k
    obtain ⟨b,hb,e⟩ := List.mem_map.mp k
    have z := inj b (List.mem_cons_of_mem _ hb) a (by simp) e
    rw [z] at hb
    exact h.1 hb

theorem filter_nodup {α : Type} (p : α → Bool) {l : List α} (n : l.Nodup) :
    (l.filter p).Nodup := List.Pairwise.filter p n

theorem halves {α : Type} (f : α → Bool) (l : List α) :
    (l.filter f).length + (l.filter (fun x => !f x)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases h : f a
    · have p : (a::t).filter f = t.filter f := List.filter_cons_of_neg (by simp [h])
      have q : (a::t).filter (fun x => !f x) = a::t.filter (fun x => !f x) :=
        List.filter_cons_of_pos (by simp [h])
      rw [p,q,List.length_cons,List.length_cons]
      omega
    · have p : (a::t).filter f = a::t.filter f := List.filter_cons_of_pos (by simp [h])
      have q : (a::t).filter (fun x => !f x) = t.filter (fun x => !f x) :=
        List.filter_cons_of_neg (by simp [h])
      rw [p,q,List.length_cons,List.length_cons]
      omega

theorem upto {n : Nat} {l : List Nat} (nl : l.Nodup)
    (small : ∀ x, x ∈ l → 0 < x ∧ x ≤ n) : l.length ≤ n := by
  have m0 : 0 ∈ List.range (n+1) := List.mem_range.mpr (by omega)
  have f := fits (m := (List.range (n+1)).erase 0) nl (by
    intro x hx
    have s := small x hx
    exact (List.mem_erase_of_ne (by omega)).mpr (List.mem_range.mpr (by omega)))
  rw [List.length_erase_of_mem m0,List.length_range] at f
  omega

theorem filled {n : Nat} {l : List Nat} (nl : l.Nodup)
    (small : ∀ x, x ∈ l → 0 < x ∧ x ≤ n) (len : l.length = n) {k : Nat}
    (pos : 0 < k) (le : k ≤ n) : k ∈ l := by
  by_cases h : k ∈ l
  · exact h
  exfalso
  have m0 : 0 ∈ List.range (n+1) := List.mem_range.mpr (by omega)
  have mk : k ∈ (List.range (n+1)).erase 0 :=
    (List.mem_erase_of_ne (by omega)).mpr (List.mem_range.mpr (by omega))
  have f := fits (m := ((List.range (n+1)).erase 0).erase k) nl (by
    intro x hx
    have s := small x hx
    have ne : x ≠ k := by
      intro z
      rw [z] at hx
      exact h hx
    exact (List.mem_erase_of_ne ne).mpr
      ((List.mem_erase_of_ne (by omega)).mpr (List.mem_range.mpr (by omega))))
  rw [List.length_erase_of_mem mk,List.length_erase_of_mem m0,List.length_range] at f
  omega

/-! ## Height, hand and order at a crossing -/

theorem weight_ne {P : Knot} {i j : Nat} (g : Generic P) (cr : Crosses P i j) :
    weight P i j ≠ weight P j i := by
  obtain ⟨_,_,⟨a,b,c,d,pa,pb,pc,pd,h⟩,_⟩ := id cr
  have pos : 0 < a+b := by omega
  intro e
  exact g.space i j a b c d cr pos h
    ((weigh ((crosses_sg P i j).mp cr).2.2 pos h).2.mpr e)

theorem over_flip {P : Knot} {i j : Nat} (g : Generic P) (cr : Crosses P i j) :
    Over P j i ↔ ¬Over P i j := by
  have ne := weight_ne g cr
  rw [over_iff P j i,over_iff P i j]
  constructor
  · rintro ⟨_,x⟩ ⟨_,y⟩
    omega
  · intro h
    have k : ¬weight P i j < weight P j i := fun x => h ⟨cr,x⟩
    exact ⟨crosses_symm cr,by omega⟩

/-- The outward normal turns both sides by the same positive factor. -/
theorem det_sides (p q r s : V3) (a b : Int) :
    det (line a b p q) (less q p) (less s r) = (a+b)*(det p q s - det p q r) := by
  simp only [det,line,plus,smul,less]
  grind

theorem positive_iff {P : Knot} {i j : Nat} (cr : Crosses P i j) :
    Positive P i j ↔ 0 < d2 P i j := by
  have sg := ((crosses_sg P i j).mp cr).2.2
  have sides : ∀ a b : Nat, det (mix a b (vert P i) (vert P (i+1)))
      (less (vert P (i+1)) (vert P i)) (less (vert P (j+1)) (vert P j)) =
      ((a : Int)+(b : Int))*(d2 P i j - d1 P i j) :=
    fun a b => det_sides _ _ _ _ (a : Int) (b : Int)
  constructor
  · rintro ⟨a,b,c,d,pos,h,D⟩
    rw [sides] at D
    rcases sg with ⟨_,x,_,_⟩ | ⟨x,y,_,_⟩
    · exact x
    · exfalso
      have k := Int.mul_pos (show (0 : Int) < (a : Int)+(b : Int) by omega)
        (show 0 < -(d2 P i j - d1 P i j) by omega)
      rw [Int.mul_neg] at k
      omega
  · intro x
    obtain ⟨_,_,⟨a,b,c,d,pa,pb,pc,pd,h⟩,_⟩ := id cr
    refine ⟨a,b,c,d,by omega,h,?_⟩
    rw [sides]
    apply Int.mul_pos
    · omega
    · rcases sg with ⟨y,_,_,_⟩ | ⟨_,y,_,_⟩ <;> omega

theorem positive_flip {P : Knot} {i j : Nat} (cr : Crosses P i j) :
    Positive P j i ↔ ¬Positive P i j := by
  rw [positive_iff (crosses_symm cr),positive_iff cr]
  rcases ((crosses_sg P i j).mp cr).2.2 with ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩
  · constructor <;> intro h <;> omega
  · constructor <;> intro h <;> omega

theorem balance {P : Knot} {i j a b c d : Nat} (cr : Crosses P i j) (pos : 0 < a+b)
    (h : Hit P i j a b c d) :
    0 < a ∧ 0 < b ∧ a*(d1 P j i).natAbs = b*(d2 P j i).natAbs := by
  obtain ⟨n1,n2,n3,n4⟩ := signs_nonzero ((crosses_sg P i j).mp cr).2.2
  obtain ⟨pa,pb,_,_⟩ := positive n1 n2 n3 n4 pos h
  refine ⟨pa,pb,?_⟩
  have e := (relations h).2.1
  have k : (a : Int)*d1 P j i = -((b : Int)*d2 P j i) := by omega
  have m := congrArg Int.natAbs k
  rw [Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_mul] at m
  exact m

theorem compare {a b e f A B C D : Nat} (pa : 0 < a) (pe : 0 < e) (pB : 0 < B)
    (pD : 0 < D) (p : a*A = b*B) (q : e*C = f*D) : b*e < f*a ↔ A*D < C*B := by
  have l : (b*e)*(B*D) = (a*e)*(A*D) := by
    calc (b*e)*(B*D) = (b*B)*(e*D) := by ac_rfl
      _ = (a*A)*(e*D) := by rw [p]
      _ = (a*e)*(A*D) := by ac_rfl
  have r : (f*a)*(B*D) = (a*e)*(C*B) := by
    calc (f*a)*(B*D) = (f*D)*(a*B) := by ac_rfl
      _ = (e*C)*(a*B) := by rw [q]
      _ = (a*e)*(C*B) := by ac_rfl
  have z1 : (b*e)*(B*D) < (f*a)*(B*D) ↔ b*e < f*a :=
    Nat.mul_lt_mul_right (Nat.mul_pos pB pD)
  have z2 : (a*e)*(A*D) < (a*e)*(C*B) ↔ A*D < C*B :=
    Nat.mul_lt_mul_left (Nat.mul_pos pa pe)
  rw [l,r] at z1
  exact z1.symm.trans z2

/-- The order of two crossings on one edge, by four determinants. -/
theorem early_iff {P : Knot} {i j k : Nat} (cj : Crosses P i j) (ck : Crosses P i k) :
    Earlier P i j k ↔
      (d1 P j i).natAbs*(d2 P k i).natAbs < (d1 P k i).natAbs*(d2 P j i).natAbs := by
  have nj := (signs_nonzero ((crosses_sg P i j).mp cj).2.2).2.2.2
  have nk := (signs_nonzero ((crosses_sg P i k).mp ck).2.2).2.2.2
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h,p,q,hj,hk,lt⟩
    obtain ⟨pa,pb,x⟩ := balance cj p hj
    obtain ⟨pe,pf,y⟩ := balance ck q hk
    exact (compare pa pe (by omega) (by omega) x y).mp lt
  · intro lt
    obtain ⟨_,_,⟨a,b,c,d,pa,pb,pc,pd,hj⟩,_⟩ := id cj
    obtain ⟨_,_,⟨e,f,g,h,pe,pf,pg,ph,hk⟩,_⟩ := id ck
    obtain ⟨_,_,x⟩ := balance cj (by omega) hj
    obtain ⟨_,_,y⟩ := balance ck (by omega) hk
    exact ⟨a,b,c,d,e,f,g,h,by omega,by omega,hj,hk,
      (compare pa pe (by omega) (by omega) x y).mpr lt⟩

theorem before_asym {P : Knot} {s t : Nat × Nat} (cs : Crosses P s.1 s.2)
    (ct : Crosses P t.1 t.2) (h : Before P s t) : ¬Before P t s := by
  intro k
  rcases h with h | ⟨h,x⟩ <;> rcases k with k | ⟨k,y⟩
  · omega
  · omega
  · omega
  · rw [← h] at ct y
    have u := (early_iff cs ct).mp x
    have v := (early_iff ct cs).mp y
    exact Nat.lt_asymm u v

theorem self_free {P : Knot} {i : Nat} (h : Crosses P i i) : False := by
  have z : d1 P i i = 0 := det_back _ _
  exact (signs_nonzero ((crosses_sg P i i).mp h).2.2).1 z

/-! ## The word of a reading -/

structure Log (P : Knot) (d : Diagram) (trip : List (Nat × Nat))
    (name : Nat → Nat → Nat) : Prop where
  nodup : trip.Nodup
  mem : ∀ s, s ∈ trip ↔ Crosses P s.1 s.2
  sort : trip.Pairwise (Before P)
  sym : ∀ i j, name i j = name j i
  range : ∀ i j, Crosses P i j → 0 < name i j ∧ name i j ≤ crossings d
  inj : ∀ i j k l, Crosses P i j → Crosses P k l → name i j = name k l →
    (i = k ∧ j = l) ∨ (i = l ∧ j = k)
  two : trip.length = 2*crossings d
  len : d.visits.length = trip.length
  read : ∀ (m : Nat) (s : Nat × Nat), trip[m]? = some s →
    (Over P s.1 s.2 → d.visits[m]? = some (Int.ofNat (name s.1 s.2))) ∧
    (Over P s.2 s.1 → d.visits[m]? = some (-Int.ofNat (name s.1 s.2)))
  hands : ∀ i j, Over P i j →
    (Positive P i j → d.hands[name i j - 1]? = some 1) ∧
    (Positive P j i → d.hands[name i j - 1]? = some (-1))

theorem log_of {P : Knot} {d : Diagram} (r : Reads P d) :
    ∃ trip name, Log P d trip name := by
  obtain ⟨t,n,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := r
  exact ⟨t,n,⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩⟩

open Classical in
noncomputable def letter (P : Knot) (name : Nat → Nat → Nat) (s : Nat × Nat) : Visit :=
  ⟨name s.1 s.2,decide (Over P s.1 s.2),
    if Over P s.1 s.2 then decide (0 < d2 P s.1 s.2) else decide (0 < d2 P s.2 s.1)⟩

theorem spell {hands : List Int} {v : Int} {n : Nat} {o b : Bool}
    (na : v.natAbs = n) (so : decide (v > 0) = o)
    (hh : decide ((hands[n-1]?.getD 0) > 0) = b) :
    (⟨v.natAbs,decide (v > 0),decide ((hands[v.natAbs-1]?.getD 0) > 0)⟩ : Visit) =
      ⟨n,o,b⟩ := by
  rw [na,so,hh]

open Classical in
theorem word {P : Knot} {d : Diagram} {trip : List (Nat × Nat)}
    {name : Nat → Nat → Nat} (g : Generic P) (l : Log P d trip name) :
    decode d = trip.map (letter P name) := by
  apply List.ext_getElem?
  intro m
  unfold decode
  rw [List.getElem?_map,List.getElem?_map]
  cases hm : trip[m]? with
  | none =>
    have e : trip.length ≤ m := List.getElem?_eq_none_iff.mp hm
    have z : d.visits[m]? = none :=
      List.getElem?_eq_none_iff.mpr (by rw [l.len]; exact e)
    rw [z] <;> rfl
  | some s =>
    have cr : Crosses P s.1 s.2 := (l.mem s).mp (List.mem_of_getElem? hm)
    have rg := l.range _ _ cr
    obtain ⟨r1,r2⟩ := l.read m s hm
    by_cases o : Over P s.1 s.2
    · rw [r1 o]
      have hh := l.hands _ _ o
      refine congrArg some ?_
      unfold letter
      rw [ite_eq_left o,decide_eq_true o]
      apply spell
      · rfl
      · apply decide_eq_true
        show (0 : Int) < ((name s.1 s.2 : Nat) : Int)
        omega
      · by_cases p : Positive P s.1 s.2
        · rw [hh.1 p,decide_eq_true ((positive_iff cr).mp p)] <;> rfl
        · rw [hh.2 ((positive_flip cr).mpr p),
            decide_eq_false (fun x => p ((positive_iff cr).mpr x))] <;> rfl
    · have o' : Over P s.2 s.1 := (over_flip g cr).mpr o
      have cs := crosses_symm cr
      rw [r2 o']
      have hh := l.hands _ _ o'
      rw [l.sym s.2 s.1] at hh
      refine congrArg some ?_
      unfold letter
      rw [ite_eq_right o,decide_eq_false o]
      apply spell
      · exact (Int.natAbs_neg _).trans rfl
      · apply decide_eq_false
        show ¬(0 : Int) < -((name s.1 s.2 : Nat) : Int)
        omega
      · by_cases p : Positive P s.2 s.1
        · rw [hh.1 p,decide_eq_true ((positive_iff cs).mp p)] <;> rfl
        · rw [hh.2 ((positive_flip cs).mpr p),
            decide_eq_false (fun x => p ((positive_iff cs).mpr x))] <;> rfl

/-- Two spellings of one list that identify the same places. -/
theorem pattern {α : Type} (t : List α) (n m : α → Nat) (o h : α → Bool)
    (same : ∀ s, s ∈ t → ∀ u, u ∈ t → (n s = n u ↔ m s = m u)) :
    Orbit (t.map (fun s => (⟨n s,o s,h s⟩ : Visit)))
      (t.map (fun s => (⟨m s,o s,h s⟩ : Visit))) := by
  classical
  have each : ∀ k : Nat, ∃ v : Nat, ∀ s, s ∈ t → n s = k → m s = v := by
    intro k
    by_cases q : ∃ u, u ∈ t ∧ n u = k
    · obtain ⟨u,hu,e⟩ := q
      exact ⟨m u,fun s hs h => (same s hs u hu).mp (h.trans e.symm)⟩
    · exact ⟨0,fun s hs h => absurd ⟨s,hs,h⟩ q⟩
  have ex : ∃ f : Nat → Nat, ∀ s, s ∈ t → f (n s) = m s :=
    ⟨fun k => Classical.choose (each k),
      fun s hs => (Classical.choose_spec (each (n s)) s hs rfl).symm⟩
  obtain ⟨f,hf⟩ := ex
  have e : (t.map (fun s => (⟨n s,o s,h s⟩ : Visit))).map (renamed f) =
      t.map (fun s => (⟨m s,o s,h s⟩ : Visit)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro s hs
    show (⟨f (n s),o s,h s⟩ : Visit) = ⟨m s,o s,h s⟩
    rw [hf s hs]
  rw [← e]
  apply Orbit.relabel
  intro u hu v hv eq
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hu
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hv
  change f (n s) = f (n r) at eq
  change n s = n r
  rw [hf s hs,hf r hr] at eq
  exact (same s hs r hr).mpr eq

theorem name_iff {P : Knot} {d : Diagram} {trip : List (Nat × Nat)}
    {name : Nat → Nat → Nat} (l : Log P d trip name) {s u : Nat × Nat}
    (cs : Crosses P s.1 s.2) (cu : Crosses P u.1 u.2) :
    name s.1 s.2 = name u.1 u.2 ↔
      (s.1 = u.1 ∧ s.2 = u.2) ∨ (s.1 = u.2 ∧ s.2 = u.1) := by
  constructor
  · exact l.inj _ _ _ _ cs cu
  · rintro (⟨a,b⟩ | ⟨a,b⟩)
    · rw [a,b]
    · rw [a,b]
      exact l.sym _ _

open Classical in
theorem reading_unique : ReadingUnique := by
  intro P d e g rd re
  obtain ⟨t,n,l⟩ := log_of rd
  obtain ⟨t',n',l'⟩ := log_of re
  have eq : t = t' := sorted_unique l.nodup l'.nodup l.sort l'.sort
    (fun x => (l.mem x).trans (l'.mem x).symm)
    (fun x hx y hy => before_asym ((l.mem x).mp hx) ((l.mem y).mp hy))
  subst eq
  refine ⟨?_,?_⟩
  · rw [word g l,word g l']
    refine pattern t (fun s => n s.1 s.2) (fun s => n' s.1 s.2)
      (fun s => decide (Over P s.1 s.2))
      (fun s => if Over P s.1 s.2 then decide (0 < d2 P s.1 s.2)
        else decide (0 < d2 P s.2 s.1)) ?_
    intro s hs u hu
    have cs := (l.mem s).mp hs
    have cu := (l.mem u).mp hu
    exact (name_iff l cs cu).trans (name_iff l' cs cu).symm
  · have a := l.two
    have b := l'.two
    omega

/-! ## Label and sign ranges -/

theorem reading_labels {P : Knot} {d : Diagram} (g : Generic P) (r : Reads P d) :
    ∀ z ∈ d.visits, 0 < z.natAbs ∧ z.natAbs ≤ crossings d := by
  obtain ⟨t,n,l⟩ := log_of r
  intro z hz
  obtain ⟨m,hm⟩ := List.mem_iff_getElem?.mp hz
  cases h : t[m]? with
  | none =>
    have e := List.getElem?_eq_none_iff.mp h
    have y : d.visits[m]? = none :=
      List.getElem?_eq_none_iff.mpr (by rw [l.len]; exact e)
    rw [y] at hm
    cases hm
  | some s =>
    have cr : Crosses P s.1 s.2 := (l.mem s).mp (List.mem_of_getElem? h)
    have rg := l.range _ _ cr
    obtain ⟨r1,r2⟩ := l.read m s h
    by_cases o : Over P s.1 s.2
    · rw [r1 o] at hm
      have e := Option.some.inj hm
      rw [← e]
      exact rg
    · rw [r2 ((over_flip g cr).mpr o)] at hm
      have e := Option.some.inj hm
      rw [← e,Int.natAbs_neg]
      exact rg

open Classical in
/-- Every name belongs to one over visit. -/
theorem named {P : Knot} {d : Diagram} {t : List (Nat × Nat)} {n : Nat → Nat → Nat}
    (g : Generic P) (l : Log P d t n) {k : Nat} (pos : 0 < k) (le : k ≤ crossings d) :
    ∃ s : Nat × Nat, Over P s.1 s.2 ∧ n s.1 s.2 = k := by
  let f : Nat × Nat → Bool := fun s => decide (Over P s.1 s.2)
  let nm : Nat × Nat → Nat := fun s => n s.1 s.2
  have over : ∀ s, s ∈ t.filter f → Crosses P s.1 s.2 ∧ Over P s.1 s.2 := by
    intro s hs
    obtain ⟨a,b⟩ := List.mem_filter.mp hs
    have b' : decide (Over P s.1 s.2) = true := b
    exact ⟨(l.mem s).mp a,of_decide_eq_true b'⟩
  have under : ∀ s, s ∈ t.filter (fun x => !f x) →
      Crosses P s.1 s.2 ∧ ¬Over P s.1 s.2 := by
    intro s hs
    obtain ⟨a,b⟩ := List.mem_filter.mp hs
    refine ⟨(l.mem s).mp a,?_⟩
    intro o
    have c : f s = true := decide_eq_true o
    have b' : (!f s) = true := b
    rw [c] at b'
    exact absurd b' (by decide)
  have pairEq : ∀ s u : Nat × Nat, s.1 = u.1 → s.2 = u.2 → s = u := by
    intro s u a b
    exact Prod.ext a b
  have n1 : ((t.filter f).map nm).Nodup := by
    apply map_nodup (filter_nodup f l.nodup)
    intro s hs u hu e
    obtain ⟨cs,os⟩ := over s hs
    obtain ⟨cu,ou⟩ := over u hu
    rcases (name_iff l cs cu).mp e with ⟨a,b⟩ | ⟨a,b⟩
    · exact pairEq s u a b
    · rw [← a,← b] at ou
      exact absurd os ((over_flip g cs).mp ou)
  have n2 : ((t.filter (fun x => !f x)).map nm).Nodup := by
    apply map_nodup (filter_nodup (fun x => !f x) l.nodup)
    intro s hs u hu e
    obtain ⟨cs,os⟩ := under s hs
    obtain ⟨cu,ou⟩ := under u hu
    rcases (name_iff l cs cu).mp e with ⟨a,b⟩ | ⟨a,b⟩
    · exact pairEq s u a b
    · rw [← a,← b] at ou
      exact absurd ((over_flip g cs).mpr os) ou
  have r1 : ∀ x, x ∈ (t.filter f).map nm → 0 < x ∧ x ≤ crossings d := by
    intro x hx
    obtain ⟨s,hs,e⟩ := List.mem_map.mp hx
    rw [← e]
    exact l.range _ _ (over s hs).1
  have r2 : ∀ x, x ∈ (t.filter (fun x => !f x)).map nm → 0 < x ∧ x ≤ crossings d := by
    intro x hx
    obtain ⟨s,hs,e⟩ := List.mem_map.mp hx
    rw [← e]
    exact l.range _ _ (under s hs).1
  have b1 := upto n1 r1
  have b2 := upto n2 r2
  have tot := halves f t
  have two := l.two
  rw [List.length_map] at b1 b2
  have full : ((t.filter f).map nm).length = crossings d := by
    rw [List.length_map]
    omega
  obtain ⟨s,hs,e⟩ := List.mem_map.mp (filled n1 r1 full pos le)
  exact ⟨s,(over s hs).2,e⟩

theorem reading_signs {P : Knot} {d : Diagram} (g : Generic P) (r : Reads P d) :
    validSigns d = true := by
  obtain ⟨t,n,l⟩ := log_of r
  apply List.all_eq_true.mpr
  intro h hh
  apply decide_eq_true
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hh
  have cap : k < crossings d := (List.getElem?_eq_some_iff.mp hk).choose
  obtain ⟨s,os,e⟩ := named g l (Nat.succ_pos k) cap
  have cr : Crosses P s.1 s.2 := os.1
  have look := l.hands _ _ os
  rw [e] at look
  have look' : (Positive P s.1 s.2 → d.hands[k]? = some 1) ∧
      (Positive P s.2 s.1 → d.hands[k]? = some (-1)) := look
  rw [hk] at look'
  by_cases p : Positive P s.1 s.2
  · exact Or.inl (Option.some.inj (look'.1 p))
  · exact Or.inr (Option.some.inj (look'.2 ((positive_flip cr).mpr p)))

/-! ## The number of crossings -/

open Classical in
theorem reading_size : ReadingSize := by
  intro P d g r
  obtain ⟨t,n,l⟩ := log_of r
  let up : Nat × Nat → Bool := fun s => decide (s.2 < s.1)
  let sw : Nat × Nat → Nat × Nat := fun s => (s.2,s.1)
  have swInj : ∀ a b : Nat × Nat, sw a = sw b → a = b := by
    intro a b e
    have e1 : a.2 = b.2 := congrArg Prod.fst e
    have e2 : a.1 = b.1 := congrArg Prod.snd e
    exact Prod.ext e2 e1
  have inA : ∀ s, s ∈ t.filter up ↔ Crosses P s.1 s.2 ∧ s.2 < s.1 := by
    intro s
    rw [List.mem_filter,l.mem]
    constructor
    · rintro ⟨c,b⟩
      have b' : decide (s.2 < s.1) = true := b
      exact ⟨c,of_decide_eq_true b'⟩
    · rintro ⟨c,b⟩
      have b' : up s = true := decide_eq_true b
      exact ⟨c,b'⟩
  have inB : ∀ s, s ∈ t.filter (fun x => !up x) ↔ Crosses P s.1 s.2 ∧ ¬s.2 < s.1 := by
    intro s
    rw [List.mem_filter,l.mem]
    constructor
    · rintro ⟨x,b⟩
      refine ⟨x,?_⟩
      intro c
      have u : up s = true := decide_eq_true c
      have b' : (!up s) = true := b
      rw [u] at b'
      exact absurd b' (by decide)
    · rintro ⟨x,c⟩
      have u : up s = false := decide_eq_false c
      have b' : (!up s) = true := by
        rw [u] <;> rfl
      exact ⟨x,b'⟩
  have nA : (t.filter up).Nodup := filter_nodup up l.nodup
  have nB : (t.filter (fun x => !up x)).Nodup :=
    filter_nodup (fun x => !up x) l.nodup
  have le1 : (t.filter up).length ≤ (t.filter (fun x => !up x)).length := by
    have k := fits (map_nodup (f := sw) nA (fun a _ b _ => swInj a b))
      (m := t.filter (fun x => !up x)) (by
        intro x hx
        obtain ⟨s,hs,e⟩ := List.mem_map.mp hx
        obtain ⟨c,lt⟩ := (inA s).mp hs
        rw [← e]
        exact (inB (sw s)).mpr ⟨crosses_symm c,Nat.lt_asymm lt⟩)
    rw [List.length_map] at k
    exact k
  have le2 : (t.filter (fun x => !up x)).length ≤ (t.filter up).length := by
    have k := fits (map_nodup (f := sw) nB (fun a _ b _ => swInj a b))
      (m := t.filter up) (by
        intro x hx
        obtain ⟨s,hs,e⟩ := List.mem_map.mp hx
        obtain ⟨c,nl⟩ := (inB s).mp hs
        rw [← e]
        refine (inA (sw s)).mpr ⟨crosses_symm c,?_⟩
        show s.1 < s.2
        have ne : s.1 ≠ s.2 := by
          intro z
          rw [z] at c
          exact self_free c
        omega)
    rw [List.length_map] at k
    exact k
  have tot := halves up t
  have two := l.two
  have half : (t.filter up).length = crossings d := by omega
  have pairs : ((List.range P.length).flatMap
      (fun i => (List.range i).map (fun j => (i,j)))).Nodup := by
    refine List.pairwise_flatMap.mpr ⟨?_,?_⟩
    · intro i _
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
  have inAll : ∀ s : Nat × Nat, s ∈ (List.range P.length).flatMap
      (fun i => (List.range i).map (fun j => (i,j))) ↔ s.1 < P.length ∧ s.2 < s.1 := by
    intro s
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨i,hi,hs⟩
      obtain ⟨j,hj,e⟩ := List.mem_map.mp hs
      rw [← e]
      exact ⟨List.mem_range.mp hi,List.mem_range.mp hj⟩
    · rintro ⟨a,b⟩
      exact ⟨s.1,List.mem_range.mpr a,
        List.mem_map.mpr ⟨s.2,List.mem_range.mpr b,rfl⟩⟩
  unfold count
  rw [List.countP_eq_length_filter,← half]
  apply Nat.le_antisymm
  · refine fits (filter_nodup _ pairs) ?_
    intro s hs
    obtain ⟨a,b⟩ := List.mem_filter.mp hs
    have b' : Crosses P s.1 s.2 := @of_decide_eq_true _ (Classical.propDecidable _) b
    exact (inA s).mpr ⟨b',((inAll s).mp a).2⟩
  · refine fits nA ?_
    intro s hs
    obtain ⟨c,lt⟩ := (inA s).mp hs
    exact List.mem_filter.mpr ⟨(inAll s).mpr ⟨c.1,lt⟩,
      @decide_eq_true _ (Classical.propDecidable _) c⟩

#print axioms word
#print axioms pattern
#print axioms reading_unique
#print axioms reading_labels
#print axioms reading_signs
#print axioms reading_size
end KT84.Actual
