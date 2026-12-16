import KT84Genus_K88
import Uncurl
import InsertFace

/- KT03 R20 K89. Two tools for the removal of crossings.
   shrink: darts are deleted from a table of cycles and the rest renamed.
   bound: the Euler bound of K88 for the faces of a record.
   No polygon file is imported. -/
namespace KT84.Shrink
open KT84.Swap
set_option maxHeartbeats 4000000

/-! ## Deleting darts -/

theorem split_length {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length+(l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : p a with
    | true =>
      rw [List.filter_cons_of_pos h,List.filter_cons_of_neg (by simp [h])]
      simp only [List.length_cons]
      omega
    | false =>
      rw [List.filter_cons_of_neg (by simp [h]),List.filter_cons_of_pos (by simp [h])]
      simp only [List.length_cons]
      omega

theorem count_none {l : List Nat} {p : Nat} (h : p ∉ l) : l.count p = 0 :=
  Nat.eq_zero_of_not_pos (fun k => h (List.count_pos_iff.mp k))

theorem nodup_of {l : List Nat} (h : ∀ p, l.count p ≤ 1) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x l ih =>
    refine List.nodup_cons.mpr ⟨?_,ih ?_⟩
    · intro m
      have a := List.count_pos_iff.mpr m
      have b := h x
      rw [List.count_cons_self] at b
      omega
    · intro p
      have b := h p
      rw [List.count_cons] at b
      split at b <;> omega

section
variable {f go G : Nat → Option Nat} {K : Nat → Bool} {M : Nat}

/-- The first kept dart after a step from a kept one, or on the way. -/
def hop (f go : Nat → Option Nat) (K : Nat → Bool) (x : Nat) : Option Nat :=
  if K x = true then (f x).bind go else go x

theorem hop_step (pass : ∀ x, x < M → K x = false → ∀ y, f x = some y → go x = go y)
    {x y : Nat} (cap : x < M) (e : f x = some y) : hop f go K x = go y := by
  unfold hop
  cases k : K x with
  | true => simp [e]
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    exact pass x cap k y e

theorem hop_new {x : Nat} (k : K x = false) : hop f go K x = go x := by
  simp [hop,k]

theorem filtered (low : ∀ x, x < M → K x = true → go x = some x)
    (pass : ∀ x, x < M → K x = false → ∀ y, f x = some y → go x = go y)
    {y : Nat} (cy : y < M) (ky : K y = true) (l : List Nat) :
    ∀ x, x < M → (∀ p, p ∈ l → p < M) → Path f x l y →
      Path (hop f go K) x (l.filter K) y := by
  induction l with
  | nil =>
    intro x cx _ h
    have e : f x = some y := h
    show hop f go K x = some y
    exact (hop_step pass cx e).trans (low y cy ky)
  | cons c l ih =>
    intro x cx cap h
    obtain ⟨h1,h2⟩ := h
    have cc := cap c (List.mem_cons.mpr (Or.inl rfl))
    have tail := ih c cc (fun p hp => cap p (List.mem_cons_of_mem _ hp)) h2
    have e := hop_step pass cx h1
    cases k : K c with
    | true =>
      rw [List.filter_cons_of_pos k]
      exact ⟨e.trans (low c cc k),tail⟩
    | false =>
      rw [List.filter_cons_of_neg (by simp [k])]
      exact path_move _ c x (e.trans (hop_new k).symm) (fun _ _ => rfl) tail

theorem renamed_path {H : Nat → Option Nat} {S : Nat → Nat}
    (link : ∀ x, x < M → K x = true → ∀ z, H x = some z → G (S x) = some (S z))
    {y : Nat} (l : List Nat) : ∀ x, x < M → K x = true →
      (∀ p, p ∈ l → p < M ∧ K p = true) → Path H x l y → Path G (S x) (l.map S) (S y) := by
  induction l with
  | nil =>
    intro x cx kx _ h
    have e : H x = some y := h
    show G (S x) = some (S y)
    exact link x cx kx y e
  | cons c l ih =>
    intro x cx kx cap h
    obtain ⟨h1,h2⟩ := h
    obtain ⟨cc,kc⟩ := cap c (List.mem_cons.mpr (Or.inl rfl))
    exact ⟨link x cx kx c h1,
      ih c cc kc (fun p hp => cap p (List.mem_cons_of_mem _ hp)) h2⟩

theorem count_back {S T : Nat → Nat} (inv : ∀ x p, K x = true → (S x = p ↔ x = T p))
    (kt : ∀ p, K (T p) = true) (p : Nat) (w : List Nat) :
    ((w.filter K).map S).count p = w.count (T p) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    cases k : K x with
    | true =>
      rw [List.filter_cons_of_pos k,List.map_cons,List.count_cons,List.count_cons,ih]
      have b : (S x == p) = (x == T p) := by
        rw [Bool.eq_iff_iff]
        simp only [beq_iff_eq]
        exact inv x p k
      rw [b]
    | false =>
      have e : x ≠ T p := by
        intro h
        rw [h,kt p] at k
        cases k
      rw [List.filter_cons_of_neg (by simp [k]),List.count_cons,ih]
      simp [e]

def keeps (K : Nat → Bool) (w : List Nat) : Bool := w.any K

def rest (K : Nat → Bool) (S : Nat → Nat) (t : List (List Nat)) : List (List Nat) :=
  (t.filter (keeps K)).map (fun w => (w.filter K).map S)

theorem rest_count {S T : Nat → Nat} (inv : ∀ x p, K x = true → (S x = p ↔ x = T p))
    (kt : ∀ p, K (T p) = true) (p : Nat) (t : List (List Nat)) :
    (rest K S t).flatten.count p = t.flatten.count (T p) := by
  induction t with
  | nil => rfl
  | cons w t ih =>
    have tail : (w::t).flatten.count (T p) = w.count (T p)+t.flatten.count (T p) := by
      rw [List.flatten_cons,List.count_append]
    rw [tail]
    cases k : keeps K w with
    | true =>
      have e : rest K S (w::t) = (w.filter K).map S :: rest K S t := by
        unfold rest
        rw [List.filter_cons_of_pos k,List.map_cons]
      rw [e,List.flatten_cons,List.count_append,ih,count_back inv kt]
    | false =>
      have e : rest K S (w::t) = rest K S t := by
        unfold rest
        rw [List.filter_cons_of_neg (by simp [k])]
      have z : w.count (T p) = 0 := by
        apply count_none
        intro m
        have bad : keeps K w = true := List.any_eq_true.mpr ⟨T p,m,kt p⟩
        rw [k] at bad
        cases bad
      rw [e,ih,z,Nat.zero_add]

/-- The table without the darts outside K, in the old numbers. -/
theorem shrink {N : Nat} {S T : Nat → Nat} {t : List (List Nat)} (P : Part f M t)
    (low : ∀ x, x < M → K x = true → go x = some x)
    (pass : ∀ x, x < M → K x = false → ∀ y, f x = some y → go x = go y)
    (link : ∀ x, x < M → K x = true → ∀ y, f x = some y → ∀ z, go y = some z →
      G (S x) = some (S z))
    (inv : ∀ x p, K x = true → (S x = p ↔ x = T p)) (kt : ∀ p, K (T p) = true)
    (lim : ∀ p, T p < M ↔ p < N) : Part G N (rest K S t) := by
  have link' : ∀ x, x < M → K x = true → ∀ z, hop f go K x = some z →
      G (S x) = some (S z) := by
    intro x cx kx z h
    unfold hop at h
    rw [ite_eq_left kx] at h
    cases e : f x with
    | none =>
      rw [e] at h
      simp at h
    | some y =>
      rw [e] at h
      exact link x cx kx y e z h
  constructor
  · intro v hv
    obtain ⟨w,hw,ev⟩ := List.mem_map.mp hv
    obtain ⟨wt,some'⟩ := List.mem_filter.mp hw
    obtain ⟨a,aw,ka⟩ := List.any_eq_true.mp some'
    have cap : ∀ p, p ∈ w → p < M := fun p hp => part_lt P wt hp
    -- start at the first kept dart of the list
    obtain ⟨b,l,ew,k0⟩ := P.loops w wt
    obtain ⟨u,c,r,el,kc,none'⟩ : ∃ u c r, w = u ++ c::r ∧ K c = true ∧
        u.filter K = [] := by
      clear ev ew k0 hw some' wt cap hv
      induction w with
      | nil => cases aw
      | cons x w ih =>
        cases k : K x with
        | true => exact ⟨[],x,w,rfl,k,rfl⟩
        | false =>
          have m : a ∈ w := by
            rcases List.mem_cons.mp aw with e | e
            · rw [← e,ka] at k
              cases k
            · exact e
          obtain ⟨u,c,r,e1,e2,e3⟩ := ih m
          refine ⟨x::u,c,r,?_,e2,?_⟩
          · rw [e1] <;> rfl
          · rw [List.filter_cons_of_neg (by simp [k])]
            exact e3
    have shape : w.filter K = c::r.filter K := by
      rw [el,List.filter_append,none',List.filter_cons_of_pos kc] <;> rfl
    have loop : Path f c (r ++ u) c := by
      cases u with
      | nil =>
        have e := List.cons.inj (ew.symm.trans el)
        rw [← e.1,List.append_nil,← e.2]
        exact k0
      | cons x u =>
        have e := List.cons.inj (ew.symm.trans el)
        have q := e.2
        change l = u ++ c::r at q
        rw [q] at k0
        obtain ⟨q1,q2⟩ := (path_split u b).mp k0
        rw [← e.1]
        exact (path_split r c).mpr ⟨q2,q1⟩
    have cw : c ∈ w := by
      rw [el]
      exact List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))
    have inside : ∀ p, p ∈ r ++ u → p ∈ w := by
      intro p hp
      rw [el]
      rcases List.mem_append.mp hp with h | h
      · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ h))
      · exact List.mem_append.mpr (Or.inl h)
    have step := filtered low pass (cap c cw) kc (r ++ u) c (cap c cw)
      (fun p hp => cap p (inside p hp)) loop
    rw [List.filter_append,none',List.append_nil] at step
    have last := renamed_path link' (r.filter K) c (cap c cw) kc (by
      intro p hp
      obtain ⟨h1,h2⟩ := List.mem_filter.mp hp
      exact ⟨cap p (inside p (List.mem_append.mpr (Or.inl h1))),h2⟩) step
    refine ⟨S c,(r.filter K).map S,?_,last⟩
    rw [← ev]
    show (w.filter K).map S = _
    rw [shape] <;> rfl
  · intro p
    rw [rest_count inv kt p t,P.once (T p)]
    by_cases h : p < N
    · rw [ite_eq_left ((lim p).mpr h),ite_eq_left h]
    · rw [ite_eq_right (fun k => h ((lim p).mp k)),ite_eq_right h]

theorem rest_length (K : Nat → Bool) (S : Nat → Nat) (t : List (List Nat)) :
    (rest K S t).length+(t.filter (fun w => !keeps K w)).length = t.length := by
  unfold rest
  rw [List.length_map]
  exact split_length (keeps K) t

end

/-! ## Faces of a record -/

open KamuiKnot.Sphere (faceNext incidenceOK checkFaces checkWalk FaceTable Diagram)
open KT84.LocalInventory (Occurs)

theorem walk_path {f : Nat → Option Nat} {a : Nat} (l : List Nat) :
    ∀ x, checkWalk f a x l = true ↔ Path f x l a := by
  induction l with
  | nil =>
    intro x
    show _ ↔ f x = some a
    simp [checkWalk]
  | cons c l ih =>
    intro x
    show _ ↔ (f x = some c ∧ Path f c l a)
    rw [← ih c]
    by_cases e : f x = some c <;> simp [checkWalk,e]

theorem check_loops {f : Nat → Option Nat} (t : FaceTable) :
    checkFaces f t = true ↔ ∀ w, w ∈ t → Loop f w := by
  induction t with
  | nil =>
    constructor
    · intro _ w hw
      cases hw
    · intro _
      rfl
  | cons u t ih =>
    cases u with
    | nil =>
      constructor
      · intro h
        simp [checkFaces] at h
      · intro h
        obtain ⟨a,l,e,_⟩ := h [] (List.mem_cons.mpr (Or.inl rfl))
        cases e
    | cons a l =>
      constructor
      · intro h w hw
        by_cases k : checkWalk f a a l = true
        · have rest' : checkFaces f t = true := by simpa [checkFaces,k] using h
          rcases List.mem_cons.mp hw with e | e
          · exact ⟨a,l,e,(walk_path l a).mp k⟩
          · exact ih.mp rest' w e
        · simp [checkFaces,k] at h
      · intro h
        obtain ⟨b,m,e,k⟩ := h (a::l) (List.mem_cons.mpr (Or.inl rfl))
        obtain ⟨e1,e2⟩ := List.cons.inj e
        rw [← e1,← e2] at k
        have k' := (walk_path l a).mpr k
        have rest' := ih.mpr (fun w hw => h w (List.mem_cons_of_mem _ hw))
        simp [checkFaces,k',rest']

theorem flat_eq (t : FaceTable) : KT84.FaceTableMap.flat t = t.flatten :=
  KT84.Reject16.flattenEq t

theorem to_part {e : Diagram} {t : FaceTable} (nz : e.cw.length ≠ 0)
    (ok : KamuiKnot.Sphere.check e t = true) :
    Part (faceNext e) (4*e.cw.length) t ∧ t.length = e.cw.length+2 := by
  have inc := (KamuiKnot.Sphere.check_sound _ _ ok).1
  have walks : checkFaces (faceNext e) t = true := by
    simpa only [KamuiKnot.Sphere.check,inc,ite_true] using ok
  obtain ⟨num,once⟩ := KT84.Uncurl.parts nz inc
  have loops := (check_loops t).mp walks
  have size : e.visits.length = 2*e.cw.length := by
    have i := inc
    simp [incidenceOK,nz] at i
    exact i.1.1.1.1
  refine ⟨⟨loops,?_⟩,num⟩
  intro p
  by_cases h : p < 4*e.cw.length
  · have k := once p h
    rw [flat_eq] at k
    rw [ite_eq_left h]
    exact (KT84.Reject16.tally p t.flatten).symm.trans k
  · rw [ite_eq_right h]
    apply count_none
    intro m
    obtain ⟨w,hw,hp⟩ := List.mem_flatten.mp m
    obtain ⟨q,hq,_⟩ := loop_next (loops w hw) hp
    have big : p ≥ 2*e.visits.length := by omega
    simp [faceNext,big] at hq

theorem of_part {e : Diagram} {t : FaceTable} (nz : e.cw.length ≠ 0) (occ : Occurs e)
    (size : e.visits.length = 2*e.cw.length) (P : Part (faceNext e) (4*e.cw.length) t)
    (num : t.length = e.cw.length+2) : KamuiKnot.Sphere.check e t = true := by
  have once : ∀ p, p < 4*e.cw.length → t.flatten.count p = 1 := by
    intro p h
    rw [P.once p,ite_eq_left h]
  have long : t.flatten.length = 4*e.cw.length := by
    have a := nodup_le (List.nodup_range : (List.range (4*e.cw.length)).Nodup) t.flatten (by
      intro x hx
      apply List.count_pos_iff.mp
      rw [once x (List.mem_range.mp hx)]
      exact Nat.one_pos)
    have nd : t.flatten.Nodup := nodup_of (part_le P)
    have b := nodup_le nd (List.range (4*e.cw.length)) (by
      intro x hx
      obtain ⟨w,hw,hp⟩ := List.mem_flatten.mp hx
      exact List.mem_range.mpr (part_lt P hw hp))
    rw [List.length_range] at a b
    omega
  have inc : incidenceOK e t = true := by
    apply KT84.Uncurl.build nz occ size num
    · rw [flat_eq]
      exact long
    · intro p hp
      rw [flat_eq]
      exact (KT84.Reject16.tally p t.flatten).trans (once p hp)
  have walks := (check_loops t).mpr P.loops
  simp [KamuiKnot.Sphere.check,inc,walks]

/-! ## The Euler bound for a record -/

open KamuiKnot.Sphere.LabelRotation (R slot unique_find hits_witness)
open KT84.Uncurl (slot_t slot_f index_lt)

theorem pick {g : Diagram} (occ : Occurs g) (size : g.visits.length = 2*g.cw.length) :
    ∃ O U : Nat → Nat, ∀ k, k < g.cw.length →
      g.visits[O k]? = some ⟨k+1,true⟩ ∧ g.visits[U k]? = some ⟨k+1,false⟩ := by
  have each : ∀ k : Nat, ∃ q : Nat × Nat, k < g.cw.length →
      g.visits[q.1]? = some ⟨k+1,true⟩ ∧ g.visits[q.2]? = some ⟨k+1,false⟩ := by
    intro k
    by_cases h : k < g.cw.length
    · have all := KT84.FaceTableMap.allLabels occ size k h
      have up := all.1
      have dn := all.2
      obtain ⟨o,atO⟩ := hits_witness (w := g.visits) (k := k+1) (s := true) (by omega)
      obtain ⟨u,atU⟩ := hits_witness (w := g.visits) (k := k+1) (s := false) (by omega)
      exact ⟨(o,u),fun _ => ⟨atO,atU⟩⟩
    · exact ⟨(0,0),fun k => absurd k h⟩
  obtain ⟨q,hq⟩ := Classical.axiomOfChoice each
  exact ⟨fun k => (q k).1,fun k => (q k).2,hq⟩

def label (g : Diagram) (i : Nat) : Nat := (g.visits[i]?.map (fun v => v.label-1)).getD 0

theorem label_at {g : Diagram} {i k : Nat} {s : Bool} (h : g.visits[i]? = some ⟨k+1,s⟩) :
    label g i = k := by
  simp [label,h]

theorem posts {g : Diagram} (occ : Occurs g) (size : g.visits.length = 2*g.cw.length) :
    ∃ O U, KT84.Genus.Posts g.cw.length (R g) O U (label g) := by
  obtain ⟨O,U,hq⟩ := pick occ size
  have all := KT84.FaceTableMap.allLabels occ size
  refine ⟨O,U,⟨?_,?_,?_⟩⟩
  · intro k hk
    obtain ⟨a,b⟩ := hq k hk
    have ca := index_lt a
    have cb := index_lt b
    refine ⟨by omega,by omega,?_,label_at a,label_at b⟩
    intro e
    rw [e] at a
    have i := Option.some.inj (a.symm.trans b)
    have j : true = false := congrArg KamuiKnot.Sphere.Visit.over i
    cases j
  · intro i hi
    have idx : i < g.visits.length := by omega
    obtain ⟨⟨m,s⟩,here⟩ : ∃ v, g.visits[i]? = some v := ⟨_,List.getElem?_eq_getElem idx⟩
    have lim := occ.labels _ (List.mem_of_getElem? here)
    change 0 < m ∧ m ≤ g.cw.length at lim
    obtain ⟨k,rfl⟩ : ∃ k, m = k+1 := ⟨m-1,by omega⟩
    have hk : k < g.cw.length := by omega
    rw [label_at here]
    obtain ⟨a,b⟩ := hq k hk
    refine ⟨hk,?_⟩
    cases s with
    | true =>
      have e := Option.some.inj ((unique_find 0 (all k hk).1 here).symm.trans
        (unique_find 0 (all k hk).1 a))
      exact Or.inl (by omega)
    | false =>
      have e := Option.some.inj ((unique_find 0 (all k hk).2 here).symm.trans
        (unique_find 0 (all k hk).2 b))
      exact Or.inr (by omega)
  · intro k hk
    obtain ⟨a,b⟩ := hq k hk
    have ne : O k ≠ U k := by
      intro e
      rw [e] at a
      have i := Option.some.inj (a.symm.trans b)
      have j : true = false := congrArg KamuiKnot.Sphere.Visit.over i
      cases j
    have cw : g.cw[k+1-1]? = some g.cw[k] := by
      rw [Nat.add_sub_cancel]
      exact List.getElem?_eq_getElem hk
    have r0 := KT84.LocalInventory.read (p := 2*O k) occ
      (by rw [show 2*O k/2 = O k by omega]; exact a) cw a b
    have r1 := KT84.LocalInventory.read (p := 2*O k+1) occ
      (by rw [show (2*O k+1)/2 = O k by omega]; exact a) cw a b
    have r2 := KT84.LocalInventory.read (p := 2*U k) occ
      (by rw [show 2*U k/2 = U k by omega]; exact b) cw a b
    have r3 := KT84.LocalInventory.read (p := 2*U k+1) occ
      (by rw [show (2*U k+1)/2 = U k by omega]; exact b) cw a b
    cases h : g.cw[k] with
    | true =>
      rw [h] at r0 r1 r2 r3
      exact Or.inl ⟨r0.trans (slot_t ne (by omega)),r2.trans (slot_t ne (by omega)),
        r1.trans (slot_t ne (by omega)),r3.trans (slot_t ne (by omega))⟩
    | false =>
      rw [h] at r0 r1 r2 r3
      exact Or.inr ⟨r0.trans (slot_f ne (by omega)),r3.trans (slot_f ne (by omega)),
        r1.trans (slot_f ne (by omega)),r2.trans (slot_f ne (by omega))⟩

theorem edge_ring {n p : Nat} (pos : 0 < n) (cap : p < 4*n) :
    KT84.Ports.adjacent (2*(2*n)) p = KT84.Genus.ring n p := by
  unfold KT84.Ports.adjacent KT84.Genus.ring
  repeat' split
  all_goals omega

/-- A record with n crossings has at most n+2 faces, valid or not. -/
theorem bound {g : Diagram} (occ : Occurs g) (size : g.visits.length = 2*g.cw.length)
    (pos : 0 < g.cw.length) {t : FaceTable} (P : Part (faceNext g) (4*g.cw.length) t) :
    t.length ≤ g.cw.length+2 := by
  obtain ⟨O,U,posts'⟩ := posts occ size
  refine KT84.Genus.bound posts' pos ?_ P
  intro p hp
  rw [KT84.Register25.arrow g (by omega),size,edge_ring pos hp]

#print axioms shrink
#print axioms to_part
#print axioms of_part
#print axioms posts
#print axioms bound
end KT84.Shrink
