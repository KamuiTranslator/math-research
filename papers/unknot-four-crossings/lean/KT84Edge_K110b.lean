import KT84Turn_K109
import KT84Step

/- KT03 R27 K110b. EdgeStep: the gauge is the same at two points of one edge.
   Both points are compared with the start c of that edge. The edges are
   summed one by one. The ends inside the triangle o b c cancel along the
   polygon, the crossings inside it cancel in pairs. What remains is the
   change along edge i and a term at c that does not depend on the point. -/
namespace KT84.Ray
open H7.Raw H7.Raw.Local KT84.Surface KT84.Actual KT84.Tint
open KT84.Arc (CutArc Alike Within cut_comm)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

/-! ## 1. One edge against the arc from o to x -/

noncomputable def hitb (P : Knot) (m : Coat) (o x : V3) (j : Nat) : Bool :=
  @decide (∃ s t c e : Nat, 0 < s ∧ 0 < t ∧ 0 < c ∧ 0 < e ∧ mix s t o x = spot P j c e ∧
    wall m (place P j c e) = true) (Classical.propDecidable _)

theorem walls_par (P : Knot) (m : Coat) (o x : V3) :
    decide (walls P m o x%2 = 1) = par (List.range P.length) (hitb P m o x) := rfl

theorem keep_a : ∀ x y z : Bool, (x && (!z && y)) = ((x && y) != (x && (y && z))) := by
  decide

theorem keep_b : ∀ w0 w w1 p : Bool, (w0 != w) = ((w0 != w1) != p) →
    w = ((true && w1) != p) := by
  decide

section
variable {P : Knot} {d : Diagram} {T : List (Nat × Nat)} {N : Nat → Nat → Nat}

/-- The wall at a point (c,e) of j on the great circle of o and x. -/
theorem cut_place (gp : Generic P) (l : Log P d T N) (m : Coat) {o x : V3}
    {j s t c e : Nat} (hc : 0 < c) (he : 0 < e) (h : mix s t o x = spot P j c e)
    (hA : det o x (vert P j) ≠ 0)
    (tie : ∀ k, Crosses P j k → det o x (cp P j k) ≠ 0) :
    (wall m (place P j 1 0) != wall m (place P j c e)) =
      par (List.range P.length) (fun k => cr P j k &&
        (!decide (Opp (det o x (vert P j)) (det o x (cp P j k))) && jump P m j k)) := by
  have z := congrArg (det o x) h
  have z : det o x (mix s t o x) = det o x (mix c e (vert P j) (vert P (j+1))) := z
  rw [det_mix o x o x s t,det_mix o x (vert P j) (vert P (j+1)) c e,det_back o x,
    det_last o x,Int.mul_zero,Int.mul_zero] at z
  have z : (c : Int)*det o x (vert P j)+(e : Int)*det o x (vert P (j+1)) = 0 := by omega
  rw [walk_split gp l (wall m) j c e]
  apply par_congr
  intro k _
  by_cases h' : Crosses P j k
  · have v : det o x (cp P j k) = (px P j k : Int)*det o x (vert P j)+
        (py P j k : Int)*det o x (vert P (j+1)) := det_mix _ _ _ _ _ _
    have q := tie k h'
    rw [v] at q
    have b := before_cut hc he hA z q
    rw [v,cr_yes h']
    by_cases w : Opp (det o x (vert P j)) ((px P j k : Int)*det o x (vert P j)+
        (py P j k : Int)*det o x (vert P (j+1)))
    · have n : ¬py P j k*c < e*px P j k := fun u => b.mp u w
      rw [decide_eq_true w,decide_eq_false n] <;> rfl
    · rw [decide_eq_false w,decide_eq_true (b.mpr w)] <;> rfl
  · rw [cr_no h'] <;> rfl

/-- The wall found on edge j, if any, by the two ends of the edge. -/
theorem edge_term (gp : Generic P) (l : Log P d T N) (m : Coat) {o x : V3} {j : Nat}
    (wide : det (vert P j) (vert P (j+1)) o ≠ 0)
    (tie : CutArc (vert P j) (vert P (j+1)) o x →
      ∀ k, Crosses P j k → det o x (cp P j k) ≠ 0) :
    hitb P m o x j =
      ((decide (CutArc (vert P j) (vert P (j+1)) o x) && wall m (place P j 0 1)) !=
        par (List.range P.length) (fun k => cr P j k &&
          (jump P m j k && decide (CutArc (vert P j) (cp P j k) o x)))) := by
  have mid : ∀ k, Crosses P j k → (CutArc (vert P j) (cp P j k) o x ↔
      CutArc (vert P j) (vert P (j+1)) o x ∧
        Opp (det o x (vert P j)) (det o x (cp P j k))) := by
    intro k h
    exact cut_mid (cross_pos h).2
  by_cases C : CutArc (vert P j) (vert P (j+1)) o x
  · obtain ⟨s,t,c,e,hs,ht,hc,he,h⟩ := (meet_iff wide).mpr C
    have hA : det o x (vert P j) ≠ 0 := by
      have C' := C
      unfold CutArc at C'
      omega
    have q := cut_place gp l m hc he h hA (tie C)
    have H : hitb P m o x j = wall m (place P j c e) := by
      cases w : wall m (place P j c e) with
      | true =>
        exact @decide_eq_true _ (Classical.propDecidable _) ⟨s,t,c,e,hs,ht,hc,he,h,w⟩
      | false =>
        apply @decide_eq_false _ (Classical.propDecidable _)
        rintro ⟨s',t',c',e',_,_,hc',he',h',w'⟩
        have z := q.trans (cut_place gp l m hc' he' h' hA (tie C)).symm
        rw [w,w'] at z
        revert z
        generalize wall m (place P j 1 0) = v
        cases v <;> decide
    have A1 := walk_all gp l (wall m) j
    have A1 : (wall m (place P j 1 0) != wall m (place P j 0 1)) =
        par (List.range P.length) (fun k => cr P j k && jump P m j k) := A1
    have A2 : par (List.range P.length) (fun k => cr P j k &&
        (!decide (Opp (det o x (vert P j)) (det o x (cp P j k))) && jump P m j k)) =
        (par (List.range P.length) (fun k => cr P j k && jump P m j k) !=
          par (List.range P.length) (fun k => cr P j k &&
            (jump P m j k && decide (CutArc (vert P j) (cp P j k) o x)))) := by
      rw [← par_add]
      apply par_congr
      intro k _
      by_cases h' : Crosses P j k
      · have e' : decide (CutArc (vert P j) (cp P j k) o x) =
            decide (Opp (det o x (vert P j)) (det o x (cp P j k))) :=
          decide_eq_decide.mpr ⟨fun z => ((mid k h').mp z).2,fun z => (mid k h').mpr ⟨C,z⟩⟩
        rw [e']
        exact keep_a _ _ _
      · rw [cr_no h'] <;> rfl
    rw [A2,← A1] at q
    rw [H,decide_eq_true C]
    exact keep_b _ _ _ _ q
  · have H : hitb P m o x j = false := by
      apply @decide_eq_false _ (Classical.propDecidable _)
      rintro ⟨s,t,c,e,hs,ht,hc,he,h,_⟩
      exact C ((meet_iff wide).mp ⟨s,t,c,e,hs,ht,hc,he,h⟩)
    have pz : par (List.range P.length) (fun k => cr P j k &&
        (jump P m j k && decide (CutArc (vert P j) (cp P j k) o x))) = false := by
      apply par_zero
      intro k _
      by_cases h' : Crosses P j k
      · have n : ¬CutArc (vert P j) (cp P j k) o x := fun z => C ((mid k h').mp z).1
        rw [decide_eq_false n,Bool.and_false,Bool.and_false]
      · rw [cr_no h'] <;> rfl
    rw [H,decide_eq_false C,pz] <;> rfl

/-! ## 2. The two arcs from o together -/

variable {o : V3} {i a b t : Nat}

theorem tie_tip (S : Stage P o i a b t) {j : Nat}
    (C : CutArc (vert P j) (vert P (j+1)) o (vert P t)) (k : Nat) (h : Crosses P j k) :
    det o (vert P t) (cp P j k) ≠ 0 := by
  have wc : det (vert P j) (vert P (j+1)) (vert P t) ≠ 0 := by
    have C' := C
    unfold CutArc at C'
    omega
  have v : det (vert P j) (vert P (j+1)) (cp P j k) =
      (px P j k : Int)*det (vert P j) (vert P (j+1)) (vert P j)+
      (py P j k : Int)*det (vert P j) (vert P (j+1)) (vert P (j+1)) := det_mix _ _ _ _ _ _
  rw [det_back,det_last,Int.mul_zero,Int.mul_zero] at v
  have v : det (vert P j) (vert P (j+1)) (cp P j k) = 0 := by omega
  apply S.ap _ _ (mark_vert S.gp t) (mark_cross h)
  rintro ⟨s,u,ne,e⟩
  have k1 := congrArg (det (vert P j) (vert P (j+1))) e
  rw [KT84.Arc.det_scale'',KT84.Arc.det_scale'',v,Int.mul_zero] at k1
  have s0 : s = 0 := (Int.mul_eq_zero.mp k1).resolve_right wc
  have k2 := congrArg (det o (spot P i a b)) e
  rw [KT84.Arc.det_scale'',KT84.Arc.det_scale'',s0,Int.zero_mul] at k2
  rcases Int.mul_eq_zero.mp k2.symm with w | w
  · rcases ne with ne | ne
    · exact ne s0
    · exact ne w
  · exact S.fa _ (mark_cross h) w

theorem mix_a : ∀ x y a b c d : Bool, (x && (y && ((a != b) != (c != d)))) =
    (((x && (y && a)) != (x && (y && b))) != ((c && (x && y)) != (x && (y && d)))) := by
  decide

theorem mix_b : ∀ a b i0 i1 w0 w1 p q r : Bool,
    (((a && w1) != p) != ((b && w1) != q)) =
      ((((((a != b) != (i0 != i1)) && w1) != ((p != q) != ((i0 && (w0 != w1)) != r))) !=
        ((i0 && w0) != (i1 && w1))) != r) := by
  decide +kernel

theorem edge_pair (S : Stage P o i a b t) (l : Log P d T N) (m : Coat) {j : Nat}
    (hj : j < P.length) : (hitb P m o (spot P i a b) j != hitb P m o (vert P t) j) =
      ((rest P m o (spot P i a b) (vert P t) j !=
        ((decide (Within o (spot P i a b) (vert P t) (vert P j)) && wall m (place P j 1 0)) !=
          (decide (Within o (spot P i a b) (vert P t) (vert P (j+1))) && wall m (place P j 0 1)))) !=
        par (List.range P.length) (fun k => cr P j k &&
          (jump P m j k && decide (Within o (spot P i a b) (vert P t) (cp P j k))))) := by
  have wide := edge_off S.gp S.ap hj
  have hb := edge_term S.gp l m (x := (spot P i a b)) wide (fun _ k h => S.fa _ (mark_cross h))
  have hc := edge_term S.gp l m (x := (vert P t)) wide (fun C k h => tie_tip S C k h)
  have E : par (List.range P.length) (fun k => cr P j k &&
      (jump P m j k && turn o (spot P i a b) (vert P t) (vert P j) (cp P j k))) =
      ((par (List.range P.length) (fun k => cr P j k &&
          (jump P m j k && decide (CutArc (vert P j) (cp P j k) o (spot P i a b)))) !=
        par (List.range P.length) (fun k => cr P j k &&
          (jump P m j k && decide (CutArc (vert P j) (cp P j k) o (vert P t))))) !=
      ((decide (Within o (spot P i a b) (vert P t) (vert P j)) &&
          (wall m (place P j 1 0) != wall m (place P j 0 1))) !=
        par (List.range P.length) (fun k => cr P j k &&
          (jump P m j k && decide (Within o (spot P i a b) (vert P t) (cp P j k)))))) := by
    rw [walk_all S.gp l (wall m) j,← par_and,← par_add,← par_add,← par_add]
    apply par_congr
    intro k _
    unfold turn half
    exact mix_a _ _ _ _ _ _
  rw [hb,hc]
  unfold rest
  rw [E]
  unfold turn half
  exact mix_b _ _ _ _ _ _ _ _ _

noncomputable def inw (P : Knot) (m : Coat) (o p q : V3) (j : Nat) : Bool :=
  decide (Within o p q (vert P j)) && wall m (place P j 1 0)

noncomputable def dbl (P : Knot) (m : Coat) (o p q : V3) (j k : Nat) : Bool :=
  cr P j k && (jump P m j k && decide (Within o p q (cp P j k)))

theorem inw_wrap (l : Log P d T N) {m : Coat} (ev : Even d m) (p q : V3) :
    inw P m o p q P.length = inw P m o p q 0 := by
  have e := vert_mod P P.length
  rw [Nat.mod_self] at e
  have w : wall m (2*crossings d) = wall m 0 := by
    unfold wall
    rw [ev.wrap true,ev.wrap false]
  unfold inw
  rw [← e,place_all l,place_first l,w]

theorem dbl_symm (gp : Generic P) (l : Log P d T N) {m : Coat} (ev : Even d m) (p q : V3)
    (j k : Nat) : dbl P m o p q j k = dbl P m o p q k j := by
  unfold dbl
  by_cases h : Crosses P j k
  · have s : jump P m j k = jump P m k j := (corners_at gp l ev h).2
    rw [cr_yes h,cr_yes (crosses_symm h),cp_symm h,s]
  · rw [cr_no h,cr_no (fun z => h (crosses_symm z))] <;> rfl

theorem sum_edges (S : Stage P o i a b t) (l : Log P d T N) {m : Coat} (ev : Even d m) :
    (par (List.range P.length) (hitb P m o (spot P i a b)) !=
      par (List.range P.length) (hitb P m o (vert P t))) =
      par (List.range P.length) (rest P m o (spot P i a b) (vert P t)) := by
  have e1 : par (List.range P.length) (fun j => hitb P m o (spot P i a b) j != hitb P m o (vert P t) j) =
      (par (List.range P.length) (hitb P m o (spot P i a b)) !=
        par (List.range P.length) (hitb P m o (vert P t))) := par_add _ _ _
  have e2 : par (List.range P.length) (fun j => hitb P m o (spot P i a b) j != hitb P m o (vert P t) j) =
      par (List.range P.length) (fun j => (rest P m o (spot P i a b) (vert P t) j !=
        (inw P m o (spot P i a b) (vert P t) j != inw P m o (spot P i a b) (vert P t) (j+1))) !=
          par (List.range P.length) (dbl P m o (spot P i a b) (vert P t) j)) := by
    apply par_congr
    intro j hj
    have q := edge_pair S l m (List.mem_range.mp hj)
    rw [place_next l j] at q
    exact q
  have e3 : par (List.range P.length) (fun j => (rest P m o (spot P i a b) (vert P t) j !=
        (inw P m o (spot P i a b) (vert P t) j !=
          inw P m o (spot P i a b) (vert P t) (j+1))) !=
          par (List.range P.length) (dbl P m o (spot P i a b) (vert P t) j)) =
      ((par (List.range P.length) (rest P m o (spot P i a b) (vert P t)) !=
        par (List.range P.length) (fun j => inw P m o (spot P i a b) (vert P t) j !=
          inw P m o (spot P i a b) (vert P t) (j+1))) !=
        par (List.range P.length) (fun j =>
          par (List.range P.length) (dbl P m o (spot P i a b) (vert P t) j))) :=
    par_three (List.range P.length) _ _ _
  have e4 : par (List.range P.length) (fun j => inw P m o (spot P i a b) (vert P t) j !=
      inw P m o (spot P i a b) (vert P t) (j+1)) =
      (inw P m o (spot P i a b) (vert P t) 0 !=
        inw P m o (spot P i a b) (vert P t) P.length) := par_steps _ _
  have e5 := par_twice (dbl P m o (spot P i a b) (vert P t)) (dbl_symm S.gp l ev (spot P i a b) (vert P t)) (by
    intro x
    unfold dbl
    rw [cr_no (not_self P x)] <;> rfl) P.length
  rw [inw_wrap l ev] at e4
  rw [← e1,e2,e3,e4,e5]
  generalize par (List.range P.length) (rest P m o (spot P i a b) (vert P t)) = x
  generalize inw P m o (spot P i a b) (vert P t) 0 = y
  revert x y
  decide

/-! ## 3. What remains at the start of edge i -/

theorem alike_both {k : Int} (hk : k ≠ 0) (x y : Int) :
    Alike (k*x) (k*y) ↔ Alike x y := by
  rcases Int.lt_or_gt_of_ne hk with h | h
  · have s1 := pos_scale (show 0 < -k by omega) x
    have s2 := pos_scale (show 0 < -k by omega) y
    rw [Int.neg_mul] at s1 s2
    unfold Alike
    omega
  · have s1 := pos_scale h x
    have s2 := pos_scale h y
    unfold Alike
    omega

theorem alike_right {k : Int} (hk : 0 < k) (x y : Int) : Alike x (k*y) ↔ Alike x y := by
  have s := pos_scale hk y
  unfold Alike
  rw [s.1,s.2]

/-- j meets the arc from b to the start of i if its crossing lies before b. -/
theorem cut_order (S : Stage P o i a b i) {j : Nat} (h : Crosses P i j) :
    CutArc (vert P j) (vert P (j+1)) (spot P i a b) (vert P i) ↔ py P i j*a < b*px P i j := by
  have sg := ((crosses_sg P i j).mp h).2.2
  have full : CutArc (vert P i) (vert P (i+1)) (vert P j) (vert P (j+1)) := sg
  have n := signs_nonzero sg
  obtain ⟨_,pa,pb,free⟩ := S.pl
  have p := cross_pos h
  have ne : j ≠ i := by
    intro z
    rw [z] at h
    exact not_self P i h
  have tie : py P i j*a ≠ b*px P i j := by
    intro u
    have k : px P i j*b = a*py P i j :=
      (Nat.mul_comm _ _).trans (u.symm.trans (Nat.mul_comm _ _))
    have r : mix (a*px P i j) (a*py P i j) (vert P i) (vert P (i+1)) =
        mix (a*px P j i) (a*py P j i) (vert P j) (vert P (j+1)) := by
      rw [← scale_point,← scale_point]
      exact congrArg (smul (a : Int)) (cross_hit h)
    apply free (px P i j) j (a*px P j i) (a*py P j i) p.1 h.2.1 ne
    unfold Hit
    rw [k,Nat.mul_comm (px P i j) a]
    exact r
  have z : (px P i j : Int)*d1 P j i+(py P i j : Int)*d2 P j i = 0 :=
    (relations (cross_hit h)).2.1
  have E : (a : Int)*d1 P j i+(b : Int)*d2 P j i ≠ 0 := by
    intro w
    have eq : ((py P i j : Int)*(a : Int)-(b : Int)*(px P i j : Int))*d1 P j i =
        (py P i j : Int)*((a : Int)*d1 P j i+(b : Int)*d2 P j i)-
        (b : Int)*((px P i j : Int)*d1 P j i+(py P i j : Int)*d2 P j i) := by
      grind
    rw [w,z] at eq
    have eq : ((py P i j : Int)*(a : Int)-(b : Int)*(px P i j : Int))*d1 P j i = 0 := by
      omega
    have k := (Int.mul_eq_zero.mp eq).resolve_right n.2.2.1
    have c1 : ((py P i j*a : Nat) : Int) = (py P i j : Int)*(a : Int) := Int.natCast_mul _ _
    have c2 : ((b*px P i j : Nat) : Int) = (b : Int)*(px P i j : Int) := Int.natCast_mul _ _
    apply tie
    omega
  have b1 := before_cut p.1 p.2 n.2.2.1 z E
  have v : det (vert P j) (vert P (j+1)) (spot P i a b) = (a : Int)*d1 P j i+(b : Int)*d2 P j i :=
    det_mix _ _ _ _ _ _
  have mid : CutArc (vert P i) (spot P i a b) (vert P j) (vert P (j+1)) ↔
      CutArc (vert P i) (vert P (i+1)) (vert P j) (vert P (j+1)) ∧
        Opp (d1 P j i) ((a : Int)*d1 P j i+(b : Int)*d2 P j i) := by
    rw [← v]
    exact cut_mid pb
  have w : CutArc (vert P j) (vert P (j+1)) (spot P i a b) (vert P i) ↔
      CutArc (vert P i) (spot P i a b) (vert P j) (vert P (j+1)) :=
    (cut_flip _ _ _ _).trans (cut_comm _ _ _ _)
  constructor
  · intro k
    have q := (mid.mp (w.mp k)).2
    have u : ¬b*px P i j < py P i j*a := fun u => b1.mp u q
    omega
  · intro k
    have u : ¬b*px P i j < py P i j*a := by omega
    have q : Opp (d1 P j i) ((a : Int)*d1 P j i+(b : Int)*d2 P j i) :=
      Classical.byContradiction (fun q => u (b1.mpr q))
    exact w.mpr (mid.mpr ⟨full,q⟩)

/-- The wall of j on the side of o is the change along i on that side. -/
theorem side_value (S : Stage P o i a b t) (l : Log P d T N) {m : Coat} (ev : Even d m)
    {j : Nat} (h : Crosses P i j) :
    cond (decide (Alike (det (vert P j) (spot P i a b) (vert P t)) (det o (spot P i a b) (vert P t))))
      (wall m (rank' P j i)) (wall m (rank' P j i+1)) =
      (m (rank' P i j) (decide (0 < det (vert P i) (vert P (i+1)) o)) !=
        m (rank' P i j+1) (decide (0 < det (vert P i) (vert P (i+1)) o))) := by
  obtain ⟨k,k0,_,_,q⟩ := plane S
  have sg := ((crosses_sg P i j).mp h).2.2
  have O := edge_off S.gp S.ap S.pl.1
  have A : Alike (det (vert P j) (spot P i a b) (vert P t)) (det o (spot P i a b) (vert P t)) ↔
      Alike (d1 P i j) (det (vert P i) (vert P (i+1)) o) := by
    rw [q (vert P j),q o]
    exact alike_both k0 _ _
  rw [(corners_at S.gp l ev h).1 (decide (0 < det (vert P i) (vert P (i+1)) o))]
  by_cases hA : Alike (d1 P i j) (det (vert P i) (vert P (i+1)) o)
  · have u : ¬(decide (0 < d2 P i j) = decide (0 < det (vert P i) (vert P (i+1)) o)) := by
      rw [decide_eq_decide]
      intro z
      unfold Alike at hA
      rcases sg with ⟨s1,s2,_,_⟩ | ⟨s1,s2,_,_⟩ <;> omega
    rw [decide_eq_true (A.mpr hA),ite_eq_right u] <;> rfl
  · have u : decide (0 < d2 P i j) = decide (0 < det (vert P i) (vert P (i+1)) o) := by
      rw [decide_eq_decide]
      unfold Alike at hA
      rcases sg with ⟨s1,s2,_,_⟩ | ⟨s1,s2,_,_⟩ <;> omega
    have nA : ¬Alike (det (vert P j) (spot P i a b) (vert P t)) (det o (spot P i a b) (vert P t)) := fun z => hA (A.mp z)
    rw [decide_eq_false nA,ite_eq_left u] <;> rfl

/-- The term at the start of edge i. The point b does not occur in it. -/
noncomputable def tipv (P : Knot) (m : Coat) (o : V3) (i : Nat) : Bool :=
  par (List.range P.length) (fun j => decide ((j+1)%P.length = i ∧
    Alike (det (vert P j) (vert P (i+1)) (vert P i)) (det o (vert P (i+1)) (vert P i)) ∧
    Alike (det o (vert P j) (vert P i)) (det o (vert P (i+1)) (vert P i))) &&
      wall m (place P j 0 1))

theorem tip_free (S : Stage P o i a b i) (j : Nat) :
    decide ((i = i ∧ (j+1)%P.length = i) ∧
      Alike (det (vert P j) (spot P i a b) (vert P i)) (det o (spot P i a b) (vert P i)) ∧
      Alike (det o (vert P j) (vert P i)) (det o (spot P i a b) (vert P i))) =
    decide ((j+1)%P.length = i ∧
      Alike (det (vert P j) (vert P (i+1)) (vert P i)) (det o (vert P (i+1)) (vert P i)) ∧
      Alike (det o (vert P j) (vert P i)) (det o (vert P (i+1)) (vert P i))) := by
  have pb : (0 : Int) < (b : Int) := by
    have := S.pl.2.2.1
    omega
  have e : ∀ w, det w (spot P i a b) (vert P i) = (b : Int)*det w (vert P (i+1)) (vert P i) := by
    intro w
    have v : det w (spot P i a b) (vert P i) = (a : Int)*det w (vert P i) (vert P i)+
      (b : Int)*det w (vert P (i+1)) (vert P i) := det_mid _ _ _ _ _ _
    rw [v,det_last,Int.mul_zero,Int.zero_add]
  rw [e (vert P j),e o]
  have nb : (b : Int) ≠ 0 := by omega
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨⟨_,x⟩,y,z⟩
    exact ⟨x,(alike_both nb _ _).mp y,(alike_right pb _ _).mp z⟩
  · rintro ⟨x,y,z⟩
    exact ⟨⟨rfl,x⟩,(alike_both nb _ _).mpr y,(alike_right pb _ _).mpr z⟩

theorem drop_a : ∀ x y : Bool, (x != (false != y)) = (x != y) := by
  decide

theorem sum_rest (S : Stage P o i a b i) (l : Log P d T N) {m : Coat} (ev : Even d m) :
    par (List.range P.length) (rest P m o (spot P i a b) (vert P i)) =
      ((m (place P i 1 0) (decide (0 < det (vert P i) (vert P (i+1)) o)) !=
        m (place P i a b) (decide (0 < det (vert P i) (vert P (i+1)) o))) !=
        tipv P m o i) := by
  have w := walk_split S.gp l
    (fun k => m k (decide (0 < det (vert P i) (vert P (i+1)) o))) i a b
  have w : (m (place P i 1 0) (decide (0 < det (vert P i) (vert P (i+1)) o)) !=
      m (place P i a b) (decide (0 < det (vert P i) (vert P (i+1)) o))) =
      par (List.range P.length) (fun j => cr P i j &&
        (decide (py P i j*a < b*px P i j) &&
          (m (rank' P i j) (decide (0 < det (vert P i) (vert P (i+1)) o)) !=
            m (rank' P i j+1) (decide (0 < det (vert P i) (vert P (i+1)) o))))) := w
  rw [w]
  unfold tipv
  rw [← par_add]
  apply par_congr
  intro j hj
  have hj := List.mem_range.mp hj
  have n0 : ¬((i = i+1 ∧ (i+1)%P.length = j) ∧
      Alike (det (vert P (j+1)) (spot P i a b) (vert P i)) (det o (spot P i a b) (vert P i)) ∧
      Alike (det o (vert P (j+1)) (vert P i)) (det o (spot P i a b) (vert P i))) := by
    intro z
    have := z.1.1
    omega
  have first : (decide (CutArc (vert P j) (vert P (j+1)) (spot P i a b) (vert P i)) &&
      cond (decide (Alike (det (vert P j) (spot P i a b) (vert P i)) (det o (spot P i a b) (vert P i))))
        (wall m (rank' P j i)) (wall m (rank' P j i+1))) =
      (cr P i j && (decide (py P i j*a < b*px P i j) &&
        (m (rank' P i j) (decide (0 < det (vert P i) (vert P (i+1)) o)) !=
          m (rank' P i j+1) (decide (0 < det (vert P i) (vert P (i+1)) o))))) := by
    by_cases h : Crosses P i j
    · rw [cr_yes h,side_value S l ev h,decide_eq_decide.mpr (cut_order S h)] <;> rfl
    · have n : ¬CutArc (vert P j) (vert P (j+1)) (spot P i a b) (vert P i) := by
        intro C
        by_cases z : j = i
        · rw [z] at C
          exact cut_flat0 (own_flat S).1 C
        · obtain ⟨_,_,_,_,_,_,_,_,_,ci⟩ := cross_cut S hj z C
          exact h (crosses_symm ci)
      rw [cr_no h,decide_eq_false n] <;> rfl
  rw [rest_value S l m hj,decide_eq_false n0,tip_free S j,first]
  exact drop_a _ _

theorem move_a : ∀ x y p q r : Bool, (x != y) = ((p != q) != r) →
    (x != q) = ((y != p) != r) := by
  decide

/-- A point of edge i against the start of edge i. -/
theorem to_start (S : Stage P o i a b i) (l : Log P d T N) {m : Coat} (ev : Even d m) :
    (decide (walls P m o (spot P i a b)%2 = 1) !=
      m (place P i a b) (decide (0 < det (vert P i) (vert P (i+1)) o))) =
    ((decide (walls P m o (vert P i)%2 = 1) !=
      m (place P i 1 0) (decide (0 < det (vert P i) (vert P (i+1)) o))) != tipv P m o i) := by
  rw [walls_par,walls_par]
  exact move_a _ _ _ _ _ ((sum_edges S l ev).trans (sum_rest S l ev))

end

/-! ## 4. EdgeStep -/

theorem gauge_value (P : Knot) (m : Coat) (o : V3) (i a b : Nat) (s : Bool) :
    gauge P m o i a b s = (decide (walls P m o (spot P i a b)%2 = 1) !=
      m (place P i a b) (decide (0 < det (vert P i) (vert P (i+1)) o))) := by
  unfold gauge found wall
  generalize decide (0 < det (vert P i) (vert P (i+1)) o) = S
  generalize decide (walls P m o (spot P i a b)%2 = 1) = w
  cases s <;> cases S <;>
    (generalize m (place P i a b) true = x
     generalize m (place P i a b) false = y
     revert w x y
     decide)

theorem edge_step : EdgeStep := by
  intro P d m o gp rd ev ap i a b a' b' s pl fa pl' fa' _
  obtain ⟨T,N,l⟩ := log_of rd
  have S : Stage P o i a b i := ⟨gp,ap,pl,fa,Or.inl rfl⟩
  have S' : Stage P o i a' b' i := ⟨gp,ap,pl',fa',Or.inl rfl⟩
  rw [gauge_value P m o i a b s,gauge_value P m o i a' b' s]
  exact (to_start S l ev).trans (to_start S' l ev).symm

#print axioms sum_edges
#print axioms sum_rest
#print axioms edge_step
end KT84.Ray
