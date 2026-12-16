import LensWord

/- TwoFace, part 3. The word of e is the word of d with the pair and the
   mates of a lens put in at the two places, and the two sides of K101 at
   these places are read from the bits p, h, r. -/
namespace KT84.FaceII
open H7.Raw H7.Raw.Local KT84.Surface KT84.Actual
set_option maxHeartbeats 4000000

/-! ## Order along the foreign edge -/

theorem foreign_order {P Q : Knot} {i f k : Nat} {c : V3} {s t x y s' t' x' y' T : Nat}
    (gq : Generic Q) (b : Bend P Q i c) (touch : ∀ j, Touch P i c j ↔ j = f)
    (cl : Crosses Q i (moved i f)) (cr : Crosses Q (i+1) (moved i f))
    (hf : f < P.length) (nf : f ≠ i) (ck : Crosses P f k) (nk : k ≠ i)
    (ps : 0 < s) (ps' : 0 < s')
    (hl : Hit Q (moved i f) i s t x y) (hr : Hit Q (moved i f) (i+1) s' t' x' y') :
    (Ahead P f (T*s+s') (T*t+t') (f,k) →
      Earlier Q (moved i f) (moved i k) i ∧ Earlier Q (moved i f) (moved i k) (i+1)) ∧
    (¬Ahead P f (T*s+s') (T*t+t') (f,k) →
      Earlier Q (moved i f) i (moved i k) ∧ Earlier Q (moved i f) (i+1) (moved i k)) := by
  have hk : k < P.length := ck.2.1
  have ck' := (cross_old b hf nf hk nk).mpr ck
  have bl := crosses_symm cl
  have br := crosses_symm cr
  obtain ⟨_,_,⟨X,Y,u,v,pX,pY,_,_,q⟩,_⟩ := id ck
  have q' : Hit Q (moved i f) (moved i k) X Y u v := by
    obtain ⟨a1,a2⟩ := edge_moved b hf nf
    obtain ⟨b1,b2⟩ := edge_moved b hk nk
    unfold Hit at q ⊢
    rw [a1,a2,b1,b2]
    exact q
  have m1 : Y*(T*s+s') = T*(Y*s)+Y*s' := by
    rw [Nat.mul_add,Nat.mul_left_comm Y T s]
  have m2 : (T*t+t')*X = T*(t*X)+t'*X := by
    rw [Nat.add_mul,Nat.mul_assoc]
  have ah' := ahead_at (A := T*s+s') (B := T*t+t') ck (by omega) q
  rw [m1,m2] at ah'
  rcases (two_quiet gq b touch cl cr).2.2 (moved i k) ck' (moved_ne nk).1 (moved_ne nk).2 with
    ⟨e1,e2⟩ | ⟨e1,e2⟩
  · have l1 := (early_at ck' bl (by omega) (by omega) q' hl).mp e1
    have l2 := (early_at ck' br (by omega) (by omega) q' hr).mp e2
    have l3 := Nat.mul_le_mul_left T (Nat.le_of_lt l1)
    exact ⟨fun _ => ⟨e1,e2⟩,fun no => absurd (ah'.mpr (by omega)) no⟩
  · have l1 := (early_at bl ck' (by omega) (by omega) hl q').mp e1
    have l2 := (early_at br ck' (by omega) (by omega) hr q').mp e2
    have l3 := Nat.mul_le_mul_left T (Nat.le_of_lt l1)
    refine ⟨fun yes => ?_,fun _ => ⟨e1,e2⟩⟩
    have l4 := ah'.mp yes
    omega

theorem strand_mem (i m : Nat) (r : Bool) (z : Nat × Nat) :
    z ∈ strand i m r ↔ z = (m,i) ∨ z = (m,i+1) := by
  cases r
  · show z ∈ [(m,i),(m,i+1)] ↔ _
    simp only [List.mem_cons,List.not_mem_nil,or_false]
  · show z ∈ [(m,i+1),(m,i)] ↔ _
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    exact Or.comm

/-- The two new visits on the bent edge. -/
def bent (i m : Nat) : List (Nat × Nat) := [(i,m),(i+1,m)]

theorem bent_mem (i m : Nat) (z : Nat × Nat) :
    z ∈ bent i m ↔ z = (i,m) ∨ z = (i+1,m) := by
  unfold bent
  simp only [List.mem_cons,List.not_mem_nil,or_false]

/-! ## The trip of Q -/

theorem trip_blocks {P Q : Knot} {d e : Diagram} {i f : Nat} {c : V3}
    {t0 tr : List (Nat × Nat)} {n n' : Nat → Nat → Nat}
    {s t x y s' t' x' y' T A0 : Nat}
    (gq : Generic Q) (b : Bend P Q i c) (touch : ∀ j, Touch P i c j ↔ j = f)
    (apart : ¬Crosses P i f)
    (cl : Crosses Q i (moved i f)) (cr : Crosses Q (i+1) (moved i f))
    (l : Log P d t0 n) (l' : Log Q e tr n')
    (ps : 0 < s) (ps' : 0 < s')
    (hl : Hit Q (moved i f) i s t x y) (hr : Hit Q (moved i f) (i+1) s' t' x' y')
    (ne : t*s' ≠ t'*s) :
    ∃ A B C, t0 = A ++ (B ++ C) ∧
      ((A.length = place P i A0 1 ∧ A.length+B.length = place P f (T*s+s') (T*t+t') ∧
        tr = A.map (raised i) ++ (bent i (moved i f) ++ (B.map (raised i) ++
          (strand i (moved i f) (decide (t'*s < t*s')) ++ C.map (raised i))))) ∨
       (A.length = place P f (T*s+s') (T*t+t') ∧ A.length+B.length = place P i A0 1 ∧
        tr = A.map (raised i) ++ (strand i (moved i f) (decide (t'*s < t*s')) ++
          (B.map (raised i) ++ (bent i (moved i f) ++ C.map (raised i)))))) := by
  have free := bare touch apart
  obtain ⟨hf,nf,_⟩ := (touch f).mpr rfl
  have bl := crosses_symm cl
  have br := crosses_symm cr
  obtain ⟨only0,only1,_⟩ := two_quiet gq b touch cl cr
  have ends : ∀ u, u ∈ t0 → Crosses P u.1 u.2 ∧ u.1 < P.length ∧ u.1 ≠ i ∧
      u.2 < P.length ∧ u.2 ≠ i := fun u hu => old_ends l free hu
  obtain ⟨m,em⟩ : ∃ m, moved i f = m := ⟨_,rfl⟩
  obtain ⟨qi,eqi⟩ : ∃ q, aheadB P i A0 1 = q := ⟨_,rfl⟩
  obtain ⟨qf,eqf⟩ : ∃ q, aheadB P f (T*s+s') (T*t+t') = q := ⟨_,rfl⟩
  have isI : ∀ u, u ∈ t0 → (qi u = true ↔ u.1 < i) := by
    intro u hu
    obtain ⟨cu,_,n1,_,_⟩ := ends u hu
    rw [← eqi,aheadB_iff]
    constructor
    · intro h
      rcases h.2 with z | ⟨z,_⟩
      · exact z
      · exact absurd z n1
    · intro h
      exact ⟨cu,Or.inl h⟩
  have isF : ∀ u, u ∈ t0 → (qf u = true ↔ Ahead P f (T*s+s') (T*t+t') u) := by
    intro u _
    rw [← eqf,aheadB_iff]
  have off : ∀ {q : Nat × Nat → Bool} {u}, q u = false → ¬q u = true := by
    intro q u h k
    rw [h] at k
    cases k
  have iT : ∀ u, u ∈ t0 → qi u = true → ∀ z, z ∈ bent i m → Before Q (raised i u) z := by
    intro u hu h z hz
    have lt := (isI u hu).mp h
    have e1 : moved i u.1 = u.1 := by
      unfold moved
      rw [ite_eq_left lt]
    rcases (bent_mem i m z).mp hz with e | e <;> rw [e]
    · refine Or.inl ?_
      show moved i u.1 < i
      omega
    · refine Or.inl ?_
      show moved i u.1 < i+1
      omega
  have iF : ∀ u, u ∈ t0 → qi u = false → ∀ z, z ∈ bent i m → Before Q z (raised i u) := by
    intro u hu h z hz
    have lt : ¬u.1 < i := fun k => off h ((isI u hu).mpr k)
    have n1 := (ends u hu).2.2.1
    have e1 : moved i u.1 = u.1+1 := by
      unfold moved
      rw [ite_eq_right lt]
    rcases (bent_mem i m z).mp hz with e | e <;> rw [e]
    · refine Or.inl ?_
      show i < moved i u.1
      omega
    · refine Or.inl ?_
      show i+1 < moved i u.1
      omega
  have fT : ∀ u, u ∈ t0 → qf u = true → ∀ z, z ∈ strand i m (decide (t'*s < t*s')) →
      Before Q (raised i u) z := by
    intro u hu h z hz
    have ah := (isF u hu).mp h
    obtain ⟨cu,_,n1,_,n2⟩ := ends u hu
    obtain ⟨j,k⟩ := u
    have cu : Crosses P j k := cu
    have n2 : k ≠ i := n2
    have both : moved i j < m ∨ (moved i j = m ∧ Earlier Q (moved i j) (moved i k) i ∧
        Earlier Q (moved i j) (moved i k) (i+1)) := by
      rw [← em]
      rcases ah.2 with w | ⟨w,_⟩
      · exact Or.inl ((moved_mono i j f).mpr w)
      · have w' : j = f := w
        subst w'
        have o := foreign_order (T := T) gq b touch cl cr hf nf cu n2 ps ps' hl hr
        exact Or.inr ⟨rfl,o.1 ah⟩
    rcases (strand_mem i m _ z).mp hz with e | e <;> rw [e] <;> rcases both with w | ⟨w,w1,w2⟩
    · exact Or.inl w
    · exact Or.inr ⟨w,w1⟩
    · exact Or.inl w
    · exact Or.inr ⟨w,w2⟩
  have fF : ∀ u, u ∈ t0 → qf u = false → ∀ z, z ∈ strand i m (decide (t'*s < t*s')) →
      Before Q z (raised i u) := by
    intro u hu h z hz
    have ah : ¬Ahead P f (T*s+s') (T*t+t') u := fun k => off h ((isF u hu).mpr k)
    obtain ⟨cu,_,n1,_,n2⟩ := ends u hu
    obtain ⟨j,k⟩ := u
    have cu : Crosses P j k := cu
    have n2 : k ≠ i := n2
    have both : m < moved i j ∨ (m = moved i j ∧ Earlier Q m i (moved i k) ∧
        Earlier Q m (i+1) (moved i k)) := by
      rw [← em]
      by_cases w : j < f
      · exact absurd ⟨cu,Or.inl w⟩ ah
      · by_cases w' : j = f
        · subst w'
          have o := foreign_order (T := T) gq b touch cl cr hf nf cu n2 ps ps' hl hr
          exact Or.inr ⟨rfl,o.2 ah⟩
        · exact Or.inl ((moved_mono i f j).mpr (by omega))
    rcases (strand_mem i m _ z).mp hz with e | e <;> rw [e] <;> rcases both with w | ⟨w,w1,w2⟩
    · exact Or.inl w
    · exact Or.inr ⟨w,w1⟩
    · exact Or.inl w
    · exact Or.inr ⟨w,w2⟩
  rw [em] at cl cr bl br hl hr only0 only1
  have sE : (bent i m).Pairwise (Before Q) := by
    unfold bent
    refine List.pairwise_cons.mpr ⟨?_,List.pairwise_singleton _ _⟩
    intro z hz
    rw [List.mem_singleton.mp hz]
    refine Or.inl ?_
    show i < i+1
    omega
  have sS : (strand i m (decide (t'*s < t*s'))).Pairwise (Before Q) := by
    by_cases w : t'*s < t*s'
    · rw [decide_eq_true w]
      show [(m,i+1),(m,i)].Pairwise (Before Q)
      refine List.pairwise_cons.mpr ⟨?_,List.pairwise_singleton _ _⟩
      intro z hz
      rw [List.mem_singleton.mp hz]
      exact Or.inr ⟨rfl,(early_at br bl (by omega) (by omega) hr hl).mpr w⟩
    · rw [decide_eq_false w]
      show [(m,i),(m,i+1)].Pairwise (Before Q)
      refine List.pairwise_cons.mpr ⟨?_,List.pairwise_singleton _ _⟩
      intro z hz
      rw [List.mem_singleton.mp hz]
      exact Or.inr ⟨rfl,(early_at bl br (by omega) (by omega) hl hr).mpr (by omega)⟩
  have up : ∀ u, u ∈ t0 → ∀ v, v ∈ t0 → Before P u v →
      Before Q (raised i u) (raised i v) := by
    intro u hu v hv h
    obtain ⟨_,h1,n1,h2,n2⟩ := ends u hu
    obtain ⟨_,k1,m1,k2,m2⟩ := ends v hv
    rcases h with h | ⟨h,k⟩
    · exact Or.inl ((moved_mono i u.1 v.1).mpr h)
    · refine Or.inr ⟨?_,early_old b h1 n1 h2 n2 k2 m2 k⟩
      show moved i u.1 = moved i v.1
      rw [h]
  have downI : ∀ u, u ∈ t0 → ∀ v, v ∈ t0 → Before P u v → qi v = true → qi u = true := by
    intro u hu v hv h k
    rw [← eqi] at k ⊢
    exact (aheadB_iff _ _ _ _ _).mpr (ahead_down (ends u hu).1 (ends v hv).1 h
      ((aheadB_iff _ _ _ _ _).mp k))
  have downF : ∀ u, u ∈ t0 → ∀ v, v ∈ t0 → Before P u v → qf v = true → qf u = true := by
    intro u hu v hv h k
    rw [← eqf] at k ⊢
    exact (aheadB_iff _ _ _ _ _).mpr (ahead_down (ends u hu).1 (ends v hv).1 h
      ((aheadB_iff _ _ _ _ _).mp k))
  have mem : ∀ z, z ∈ tr ↔ z ∈ t0.map (raised i) ∨ z ∈ bent i m ∨
      z ∈ strand i m (decide (t'*s < t*s')) := by
    intro z
    rw [old_trip b free l l',List.mem_filter,bent_mem,strand_mem]
    constructor
    · intro h
      have cz := (l'.mem z).mp h
      by_cases o : old i z = true
      · exact Or.inl ⟨h,o⟩
      · by_cases z1 : z.1 = i
        · rw [z1] at cz
          exact Or.inr (Or.inl (Or.inl (Prod.ext z1 ((only0 _).mp cz))))
        by_cases z2 : z.1 = i+1
        · rw [z2] at cz
          exact Or.inr (Or.inl (Or.inr (Prod.ext z2 ((only1 _).mp cz))))
        by_cases z3 : z.2 = i
        · rw [z3] at cz
          exact Or.inr (Or.inr (Or.inl (Prod.ext ((only0 _).mp (crosses_symm cz)) z3)))
        by_cases z4 : z.2 = i+1
        · rw [z4] at cz
          exact Or.inr (Or.inr (Or.inr (Prod.ext ((only1 _).mp (crosses_symm cz)) z4)))
        · exact absurd ((old_iff i z).mpr ⟨z1,z2,z3,z4⟩) o
    · rintro (h | (h | h) | (h | h))
      · exact h.1
      · rw [h]
        exact (l'.mem _).mpr cl
      · rw [h]
        exact (l'.mem _).mpr cr
      · rw [h]
        exact (l'.mem _).mpr bl
      · rw [h]
        exact (l'.mem _).mpr br
  have asym : ∀ u, u ∈ tr → ∀ v, v ∈ tr → Before Q u v → ¬Before Q v u := fun u hu v hv =>
    before_asym ((l'.mem u).mp hu) ((l'.mem v).mp hv)
  have pI : place P i A0 1 = (t0.filter qi).length := by
    rw [← eqi]
    exact place_trip l i A0 1
  have pF : place P f (T*s+s') (T*t+t') = (t0.filter qf).length := by
    rw [← eqf]
    exact place_trip l f _ _
  rw [em,pI,pF]
  by_cases lt : i < f
  · have big : i+1 < m := by
      rw [← em]
      unfold moved
      rw [ite_eq_right (by omega)]
      omega
    have sub : ∀ u, u ∈ t0 → qi u = true → qf u = true := by
      intro u hu h
      have k := (isI u hu).mp h
      exact (isF u hu).mpr ⟨(ends u hu).1,Or.inl (by omega)⟩
    obtain ⟨A,B,C,e0,e1,e2,e3⟩ := blocks l.sort l'.sort l'.nodup downI downF sub up iT iF fT fF
      sE sS (by
        intro u hu v hv
        rcases (bent_mem i m u).mp hu with h | h <;>
          rcases (strand_mem i m _ v).mp hv with k | k <;> rw [h,k] <;> refine Or.inl ?_
        · show i < m
          omega
        · show i < m
          omega
        · show i+1 < m
          omega
        · show i+1 < m
          omega) mem asym
    exact ⟨A,B,C,e0,Or.inl ⟨e1,e2,e3⟩⟩
  · have small : m < i := by
      rw [← em]
      unfold moved
      rw [ite_eq_left (by omega)]
      omega
    have sub : ∀ u, u ∈ t0 → qf u = true → qi u = true := by
      intro u hu h
      have k := (isF u hu).mp h
      refine (isI u hu).mpr ?_
      rcases k.2 with w | ⟨w,_⟩ <;> omega
    obtain ⟨A,B,C,e0,e1,e2,e3⟩ := blocks l.sort l'.sort l'.nodup downF downI sub up fT fF iT iF
      sS sE (by
        intro u hu v hv
        rcases (strand_mem i m _ u).mp hu with h | h <;>
          rcases (bent_mem i m v).mp hv with k | k <;> rw [h,k] <;> refine Or.inl ?_
        · show m < i
          omega
        · show m < i+1
          omega
        · show m < i
          omega
        · show m < i+1
          omega) (fun z => (mem z).trans (or_congr Iff.rfl Or.comm)) asym
    exact ⟨A,B,C,e0,Or.inr ⟨e1,e2,e3⟩⟩

/-! ## Letters -/

open Classical in
/-- Names 1, ..., N for the old crossings, N+1 and N+2 for the new ones. -/
theorem relabelled {P Q : Knot} {d e : Diagram} {i f : Nat} {c : V3}
    {t0 tr : List (Nat × Nat)} {n n' : Nat → Nat → Nat}
    (gq : Generic Q) (b : Bend P Q i c) (touch : ∀ j, Touch P i c j ↔ j = f)
    (apart : ¬Crosses P i f)
    (cl : Crosses Q i (moved i f)) (cr : Crosses Q (i+1) (moved i f))
    (l : Log P d t0 n) (l' : Log Q e tr n') :
    Orbit (decode e) (tr.map (fun u => (⟨label n (crossings d) i u,(letter Q n' u).over,
      (letter Q n' u).hand⟩ : Visit))) := by
  have free := bare touch apart
  obtain ⟨only0,only1,_⟩ := two_quiet gq b touch cl cr
  obtain ⟨hf,nf,_⟩ := (touch f).mpr rfl
  have m0 := (moved_ne nf).1
  have m1 := (moved_ne nf).2
  rw [word gq l']
  have eta : tr.map (letter Q n') = tr.map (fun u => (⟨n' u.1 u.2,(letter Q n' u).over,
      (letter Q n' u).hand⟩ : Visit)) := by
    apply List.map_congr_left
    intro u _
    rfl
  rw [eta]
  refine pattern tr (fun u => n' u.1 u.2) (fun u => label n (crossings d) i u)
    (fun u => (letter Q n' u).over) (fun u => (letter Q n' u).hand) ?_
  /- what a visit of Q is, and its label -/
  have kind : ∀ u, u ∈ tr →
      (∃ v, v ∈ t0 ∧ u = raised i v ∧ label n (crossings d) i u = n v.1 v.2 ∧
        0 < n v.1 v.2 ∧ n v.1 v.2 ≤ crossings d) ∨
      ((u = (i,moved i f) ∨ u = (moved i f,i)) ∧ label n (crossings d) i u = crossings d+1) ∨
      ((u = (i+1,moved i f) ∨ u = (moved i f,i+1)) ∧
        label n (crossings d) i u = crossings d+2) := by
    intro u hu
    have cu := (l'.mem u).mp hu
    by_cases o : old i u = true
    · have k : u ∈ t0.map (raised i) := by
        rw [old_trip b free l l']
        exact List.mem_filter.mpr ⟨hu,o⟩
      obtain ⟨v,hv,ev⟩ := List.mem_map.mp k
      obtain ⟨cv,_,n1,_,n2⟩ := old_ends l free hv
      refine Or.inl ⟨v,hv,ev.symm,?_,l.range _ _ cv⟩
      rw [← ev]
      exact label_old n1 n2
    · refine Or.inr ?_
      by_cases z1 : u.1 = i
      · rw [z1] at cu
        have e' : u = (i,moved i f) := Prod.ext z1 ((only0 _).mp cu)
        exact Or.inl ⟨Or.inl e',label_one (Or.inl z1)⟩
      by_cases z3 : u.2 = i
      · rw [z3] at cu
        have e' : u = (moved i f,i) := Prod.ext ((only0 _).mp (crosses_symm cu)) z3
        exact Or.inl ⟨Or.inr e',label_one (Or.inr z3)⟩
      have no : ¬(u.1 = i ∨ u.2 = i) := fun z => z.elim z1 z3
      by_cases z2 : u.1 = i+1
      · rw [z2] at cu
        have e' : u = (i+1,moved i f) := Prod.ext z2 ((only1 _).mp cu)
        exact Or.inr ⟨Or.inl e',label_two no (Or.inl z2)⟩
      by_cases z4 : u.2 = i+1
      · rw [z4] at cu
        have e' : u = (moved i f,i+1) := Prod.ext ((only1 _).mp (crosses_symm cu)) z4
        exact Or.inr ⟨Or.inr e',label_two no (Or.inr z4)⟩
      · exact absurd ((old_iff i u).mpr ⟨z1,z2,z3,z4⟩) o
  have back : ∀ u, u ∈ tr → ∀ v, v ∈ tr →
      label n (crossings d) i u = label n (crossings d) i v →
      (u.1 = v.1 ∧ u.2 = v.2) ∨ (u.1 = v.2 ∧ u.2 = v.1) := by
    intro u hu v hv e'
    rcases kind u hu with ⟨a,ha,ea,la,pa,qa⟩ | ⟨ka,la⟩ | ⟨ka,la⟩ <;>
      rcases kind v hv with ⟨a',ha',ea',la',pa',qa'⟩ | ⟨ka',la'⟩ | ⟨ka',la'⟩
    · rw [la,la'] at e'
      have k := (name_iff l ((l.mem a).mp ha) ((l.mem a').mp ha')).mp e'
      rw [ea,ea']
      rcases k with ⟨k1,k2⟩ | ⟨k1,k2⟩
      · exact Or.inl ⟨congrArg (moved i) k1,congrArg (moved i) k2⟩
      · exact Or.inr ⟨congrArg (moved i) k1,congrArg (moved i) k2⟩
    · omega
    · omega
    · omega
    · rcases ka with k | k <;> rcases ka' with k' | k' <;> rw [k,k']
      · exact Or.inl ⟨rfl,rfl⟩
      · exact Or.inr ⟨rfl,rfl⟩
      · exact Or.inr ⟨rfl,rfl⟩
      · exact Or.inl ⟨rfl,rfl⟩
    · omega
    · omega
    · omega
    · rcases ka with k | k <;> rcases ka' with k' | k' <;> rw [k,k']
      · exact Or.inl ⟨rfl,rfl⟩
      · exact Or.inr ⟨rfl,rfl⟩
      · exact Or.inr ⟨rfl,rfl⟩
      · exact Or.inl ⟨rfl,rfl⟩
  intro u hu v hv
  have nm := name_iff l' ((l'.mem u).mp hu) ((l'.mem v).mp hv)
  constructor
  · intro h
    rcases nm.mp h with ⟨x,y⟩ | ⟨x,y⟩
    · have e' : u = v := Prod.ext x y
      show label n (crossings d) i u = label n (crossings d) i v
      rw [e']
    · have e' : u = (v.2,v.1) := Prod.ext x y
      show label n (crossings d) i u = label n (crossings d) i v
      rw [e']
      exact label_swap l.sym _ _ _ _
  · intro h
    exact nm.mpr (back u hu v hv h)

theorem bit_flip {p : Bool} {x y : Int} (h : 0 < x ↔ ¬0 < y) (e : p = decide (0 < y)) :
    (false == p) = decide (0 < x) := by
  rw [e]
  by_cases z : 0 < y
  · rw [decide_eq_true z,decide_eq_false (fun w => h.mp w z)] <;> rfl
  · rw [decide_eq_false z,decide_eq_true (h.mpr z)] <;> rfl

theorem true_bit : ∀ p : Bool, (true == p) = p := by decide

/-- The word of e, in one of the two orders of the strands. -/
theorem lens_word {P Q : Knot} {d e : Diagram} {i f : Nat} {c : V3}
    {s t x y s' t' x' y' T A0 : Nat}
    (gp : Generic P) (gq : Generic Q) (b : Bend P Q i c)
    (touch : ∀ j, Touch P i c j ↔ j = f) (apart : ¬Crosses P i f)
    (cl : Crosses Q i (moved i f)) (cr : Crosses Q (i+1) (moved i f))
    (side : (Over Q i (moved i f) ∧ Over Q (i+1) (moved i f)) ∨
      (Over Q (moved i f) i ∧ Over Q (moved i f) (i+1)))
    (rd : Reads P d) (re : Reads Q e) (ps : 0 < s) (ps' : 0 < s')
    (hl : Hit Q (moved i f) i s t x y) (hr : Hit Q (moved i f) (i+1) s' t' x' y')
    (ne : t*s' ≠ t'*s) :
    ∃ (wA wB wC : Word) (p h : Bool), decode d = wA ++ (wB ++ wC) ∧
      (decode d).length = 2*crossings d ∧ (p == h) = decide (0 < d2 Q i (moved i f)) ∧
      ((wA.length = place P i A0 1 ∧ wA.length+wB.length = place P f (T*s+s') (T*t+t') ∧
        Orbit (decode e) (wA ++ (pair (crossings d+1) (crossings d+2) p h (!h) ++ (wB ++
          (mates (crossings d+1) (crossings d+2) p h (!h) (decide (t'*s < t*s')) ++ wC))))) ∨
       (wA.length = place P f (T*s+s') (T*t+t') ∧ wA.length+wB.length = place P i A0 1 ∧
        Orbit (decode e) (wA ++ (mates (crossings d+1) (crossings d+2) p h (!h)
          (decide (t'*s < t*s')) ++ (wB ++
          (pair (crossings d+1) (crossings d+2) p h (!h) ++ wC)))))) := by
  obtain ⟨t0,n,l⟩ := log_of rd
  obtain ⟨tr,n',l'⟩ := log_of re
  have free := bare touch apart
  obtain ⟨hf,nf,_⟩ := (touch f).mpr rfl
  have m0 := (moved_ne nf).1
  have m1 := (moved_ne nf).2
  obtain ⟨A,B,C,e0,two⟩ := trip_blocks (T := T) (A0 := A0) gq b touch apart cl cr l l' ps ps'
    hl hr ne
  obtain ⟨p,h,lu,lv,la,lb⟩ := lens_letters (n := n') gq l'.sym cl cr side
  have orb := relabelled gq b touch apart cl cr l l'
  obtain ⟨g,eg⟩ : ∃ g : Nat × Nat → Visit, (fun u => (⟨label n (crossings d) i u,
    (letter Q n' u).over,(letter Q n' u).hand⟩ : Visit)) = g := ⟨_,rfl⟩
  have ag : ∀ u, g u = ⟨label n (crossings d) i u,(letter Q n' u).over,
      (letter Q n' u).hand⟩ := by
    intro u
    rw [← eg]
  rw [eg] at orb
  have nx : i+1 ≠ i := by omega
  have g1 : g (i,moved i f) = ⟨crossings d+1,p,h⟩ := by
    rw [ag,lu,label_one (s := (i,moved i f)) (i := i) (Or.inl rfl)] <;> rfl
  have g2 : g (i+1,moved i f) = ⟨crossings d+2,p,!h⟩ := by
    rw [ag,lv,label_two (s := (i+1,moved i f)) (i := i) (fun z => z.elim nx m0)
      (Or.inl rfl)] <;> rfl
  have g3 : g (moved i f,i) = ⟨crossings d+1,!p,h⟩ := by
    rw [ag,la,label_one (s := (moved i f,i)) (i := i) (Or.inr rfl)] <;> rfl
  have g4 : g (moved i f,i+1) = ⟨crossings d+2,!p,!h⟩ := by
    rw [ag,lb,label_two (s := (moved i f,i+1)) (i := i) (fun z => z.elim m0 nx)
      (Or.inr rfl)] <;> rfl
  have old' : ∀ X : List (Nat × Nat), (∀ u, u ∈ X → u ∈ t0) →
      (X.map (raised i)).map g = X.map (letter P n) := by
    intro X sub
    rw [List.map_map]
    apply List.map_congr_left
    intro u hu
    obtain ⟨_,h1,n1,h2,n2⟩ := old_ends l free (sub u hu)
    show g (raised i u) = letter P n u
    rw [ag,label_old n1 n2]
    obtain ⟨j,k⟩ := u
    have h1 : j < P.length := h1
    have n1 : j ≠ i := n1
    have h2 : k < P.length := h2
    have n2 : k ≠ i := n2
    show (⟨n j k,(letter Q n' (moved i j,moved i k)).over,
      (letter Q n' (moved i j,moved i k)).hand⟩ : Visit) = letter P n (j,k)
    by_cases o : Over P j k
    · rw [letter_over ((over_old b h1 n1 h2 n2).mpr o),letter_over o,
        (same_d b h1 n1 h2 n2).2] <;> rfl
    · rw [letter_under (fun z => o ((over_old b h1 n1 h2 n2).mp z)),letter_under o,
        (same_d b h2 n2 h1 n1).2] <;> rfl
  have eb : (bent i (moved i f)).map g =
      pair (crossings d+1) (crossings d+2) p h (!h) := by
    show [g (i,moved i f),g (i+1,moved i f)] = _
    rw [g1,g2] <;> rfl
  have es : ∀ r, (strand i (moved i f) r).map g =
      mates (crossings d+1) (crossings d+2) p h (!h) r := by
    intro r
    cases r
    · show [g (moved i f,i),g (moved i f,i+1)] = _
      rw [g3,g4] <;> rfl
    · show [g (moved i f,i+1),g (moved i f,i)] = _
      rw [g3,g4] <;> rfl
  have inA : ∀ u, u ∈ A → u ∈ t0 := by
    intro u hu
    rw [e0]
    exact List.mem_append_left _ hu
  have inB : ∀ u, u ∈ B → u ∈ t0 := by
    intro u hu
    rw [e0]
    exact List.mem_append_right _ (List.mem_append_left _ hu)
  have inC : ∀ u, u ∈ C → u ∈ t0 := by
    intro u hu
    rw [e0]
    exact List.mem_append_right _ (List.mem_append_right _ hu)
  have hand : (p == h) = decide (0 < d2 Q i (moved i f)) := by
    have sg := ((crosses_sg Q i (moved i f)).mp cl).2.2
    by_cases o : Over Q i (moved i f)
    · have k := (letter_over (n := n') o).symm.trans lu
      have k1 : true = p := congrArg Visit.over k
      have k2 : decide (0 < d2 Q i (moved i f)) = h := congrArg Visit.hand k
      rw [← k1,← k2]
      exact true_bit _
    · have k := (letter_under (n := n') o).symm.trans lu
      have k1 : false = p := congrArg Visit.over k
      have k2 : decide (0 < d2 Q (moved i f) i) = h := congrArg Visit.hand k
      rw [← k1]
      refine bit_flip ?_ k2.symm
      rcases sg with ⟨a1,a2,a3,a4⟩ | ⟨a1,a2,a3,a4⟩ <;> constructor <;> intro z <;> omega
  have wd := word gp l
  refine ⟨A.map (letter P n),B.map (letter P n),C.map (letter P n),p,h,?_,?_,hand,?_⟩
  · rw [wd,e0,List.map_append,List.map_append]
  · rw [wd,List.length_map]
    exact l.two
  · rcases two with ⟨k1,k2,k3⟩ | ⟨k1,k2,k3⟩
    · refine Or.inl ⟨by rw [List.length_map,k1],by rw [List.length_map,List.length_map,k2],?_⟩
      rw [k3] at orb
      simp only [List.map_append] at orb
      rw [old' A inA,old' B inB,old' C inC,eb,es] at orb
      exact orb
    · refine Or.inr ⟨by rw [List.length_map,k1],by rw [List.length_map,List.length_map,k2],?_⟩
      rw [k3] at orb
      simp only [List.map_append] at orb
      rw [old' A inA,old' B inB,old' C inC,eb,es] at orb
      exact orb

/-! ## Signs of the sides -/

theorem bool_side : ∀ w g : Bool, (!(w == g)) = !((g) != (!w)) := by decide

theorem pos_mul_iff {W E q D : Int} (hq : 0 < q) (hD : D ≠ 0) (h : W*E = q*D) :
    (0 < D ↔ (0 < W ↔ 0 < E)) := by
  have hW : W ≠ 0 := by
    intro z
    rw [z,Int.zero_mul] at h
    exact Int.mul_ne_zero (by omega) hD h.symm
  have hE : E ≠ 0 := by
    intro z
    rw [z,Int.mul_zero] at h
    exact Int.mul_ne_zero (by omega) hD h.symm
  have s := (same_sign (y := q) (a := 1) (u := D) (w := W*E) hq (by decide)
    (by rw [Int.one_mul,h])).1
  rw [s]
  by_cases w : 0 < W <;> by_cases g : 0 < E
  · exact ⟨fun _ => ⟨fun _ => g,fun _ => w⟩,fun _ => Int.mul_pos w g⟩
  · have k := Int.mul_pos w (show 0 < -E by omega)
    rw [Int.mul_neg] at k
    exact ⟨fun z => by omega,fun z => absurd (z.mp w) g⟩
  · have k := Int.mul_pos (show 0 < -W by omega) g
    rw [Int.neg_mul] at k
    exact ⟨fun z => by omega,fun z => absurd (z.mpr g) w⟩
  · have k := Int.mul_pos (show 0 < -W by omega) (show 0 < -E by omega)
    rw [Int.neg_mul,Int.mul_neg,Int.neg_neg] at k
    exact ⟨fun _ => ⟨fun z => absurd z w,fun z => absurd z g⟩,fun _ => k⟩

theorem lens_signs {a c b u v : V3} {s t x y s' t' x' y' T A : Nat}
    (D : det a c b ≠ 0) (ps : 0 < s) (px : 0 < x) (py : 0 < y) (px' : 0 < x')
    (py' : 0 < y') (pT : 0 < T) (pA : 0 < A)
    (el : mix s t u v = mix x y a c) (er : mix s' t' u v = mix x' y' c b) :
    t*s' ≠ t'*s ∧
    decide (0 < det u v (mix A 1 a b)) = decide (0 < det a c v) ∧
    decide (0 < det a b (mix (T*s+s') (T*t+t') u v)) =
      !((decide (0 < det a c v)) != (decide (t'*s < t*s'))) := by
  have pos : ∀ {n m : Nat}, 0 < n → 0 < m → (0 : Int) < (n : Int)*(m : Int) := by
    intro n m hn hm
    exact Int.mul_pos (by omega) (by omega)
  obtain ⟨W,eW⟩ : ∃ W : Int, (s : Int)*(t' : Int)-(t : Int)*(s' : Int) = W := ⟨_,rfl⟩
  have wa : W*det u v a = ((y : Int)*(y' : Int))*det a c b := by
    rw [← eW,← det_two,el,er,corner_a]
  have wb : W*det u v b = ((x : Int)*(x' : Int))*det a c b := by
    rw [← eW,← det_two,el,er,corner_b]
  have we : W*det a c v = ((s : Int)*(y' : Int))*det a c b := by
    have e1 := congrArg (det a c) el
    have e2 := congrArg (det a c) er
    have z1 : det a c (mix x y a c) = 0 := det_own a c _ _
    have z2 : det a c (mix x' y' c b) = (y' : Int)*det a c b := by
      rw [det_mix,det_last,Int.mul_zero,Int.zero_add]
    rw [z1,det_mix] at e1
    rw [z2,det_mix] at e2
    have k : W*det a c v = (s : Int)*((s' : Int)*det a c u+(t' : Int)*det a c v)-
        (s' : Int)*((s : Int)*det a c u+(t : Int)*det a c v) := by
      rw [← eW]
      grind
    rw [k,e1,e2]
    grind
  obtain ⟨hW,na,nb,ab⟩ := same_side (pos py py') (pos px px') wa wb D
  obtain ⟨_,_,_,ae⟩ := same_side (pos py py') (pos ps py') wa we D
  have cast1 : ((t*s' : Nat) : Int) = (t : Int)*(s' : Int) := Int.natCast_mul _ _
  have cast2 : ((t'*s : Nat) : Int) = (s : Int)*(t' : Int) := by
    rw [Int.natCast_mul,Int.mul_comm]
  refine ⟨by omega,?_,?_⟩
  · apply decide_eq_decide.mpr
    rw [det_mix]
    exact (blend_side pA Nat.one_pos na nb ab).2.trans ae
  · have yy : det a b (mix (T*s+s') (T*t+t') u v) = ((T*y+x' : Nat) : Int)*(-det a c b) := by
      rw [← mix_mix,el,er,mix_sides,det_base,← KT84.Arc.det_turned]
    have big : (0 : Int) < ((T*y+x' : Nat) : Int) := by
      have := Nat.mul_pos pT py
      omega
    have s1 := (same_sign (y := ((T*y+x' : Nat) : Int)) (a := 1) (u := -det a c b)
      (w := det a b (mix (T*s+s') (T*t+t') u v)) big (by decide) (by rw [Int.one_mul,yy])).1
    have s2 := pos_mul_iff (pos ps py') D we
    have b1 : decide (0 < det a b (mix (T*s+s') (T*t+t') u v)) = !decide (0 < det a c b) := by
      apply flip_decide
      rw [← s1]
      omega
    have b2 : decide (0 < det a c b) = (decide (0 < W) == decide (0 < det a c v)) := by
      by_cases w : 0 < W <;> by_cases g : 0 < det a c v
      · rw [decide_eq_true w,decide_eq_true g,
          decide_eq_true (s2.mpr ⟨fun _ => g,fun _ => w⟩)] <;> rfl
      · rw [decide_eq_true w,decide_eq_false g,
          decide_eq_false (fun z => g ((s2.mp z).mp w))] <;> rfl
      · rw [decide_eq_false w,decide_eq_true g,
          decide_eq_false (fun z => w ((s2.mp z).mpr g))] <;> rfl
      · rw [decide_eq_false w,decide_eq_false g,
          decide_eq_true (s2.mpr ⟨fun z => absurd z w,fun z => absurd z g⟩)] <;> rfl
    have b3 : decide (t'*s < t*s') = !decide (0 < W) := by
      apply flip_decide
      constructor
      · intro z
        omega
      · intro z
        omega
    rw [b1,b2,b3]
    exact bool_side _ _

#print axioms trip_blocks
#print axioms lens_word
#print axioms lens_signs
end KT84.FaceII
