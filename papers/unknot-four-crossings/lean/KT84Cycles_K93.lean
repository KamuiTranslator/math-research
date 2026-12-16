import KT84Unlens_K90

/- KT03 R21 K93. Every injective map of the numbers below M to themselves
   has a table of cycles, and two tables of one map have the same length.
   For a record with one over and one under visit for each name, the face
   map is such a map. No polygon file is imported. -/
namespace KT84.Cycles
open KT84.Swap
open KT84.Shrink (count_none posts edge_ring)
set_option maxHeartbeats 4000000

/-! ## Existence -/

theorem path_last {f : Nat → Option Nat} {y : Nat} (l : List Nat) :
    ∀ x, Path f x l y → ∃ z, z ∈ x::l ∧ f z = some y := by
  induction l with
  | nil =>
    intro x h
    exact ⟨x,List.mem_cons.mpr (Or.inl rfl),h⟩
  | cons c l ih =>
    intro x h
    obtain ⟨z,hz,e⟩ := ih c h.2
    exact ⟨z,List.mem_cons_of_mem _ hz,e⟩

theorem loop_prev {f : Nat → Option Nat} {w : List Nat} {p : Nat} (h : Loop f w)
    (hp : p ∈ w) : ∃ z, z ∈ w ∧ f z = some p := by
  obtain ⟨l,k,c⟩ := loop_turn h hp
  obtain ⟨z,hz,e⟩ := path_last l p k
  exact ⟨z,mem_count (fun q => (c q).symm) hz,e⟩

theorem exists_part : ∀ (M : Nat) (f : Nat → Option Nat),
    (∀ p, p < M → ∃ q, q < M ∧ f p = some q) →
    (∀ p q r, p < M → q < M → f p = some r → f q = some r → p = q) →
    ∃ t, Part f M t := by
  intro M
  induction M with
  | zero =>
    intro f _ _
    refine ⟨[],⟨?_,?_⟩⟩
    · intro w hw
      cases hw
    · intro p
      simp
  | succ M ih =>
    intro f tot inj
    obtain ⟨y,hy,ey⟩ := tot M (by omega)
    -- the map with M left out
    let b : Nat → Option Nat := fun p => if f p = some M then f M else f p
    have btot : ∀ p, p < M → ∃ q, q < M ∧ b p = some q := by
      intro p hp
      obtain ⟨q,hq,e⟩ := tot p (by omega)
      by_cases k : f p = some M
      · refine ⟨y,?_,?_⟩
        · have ne : y ≠ M := by
            intro i
            rw [i] at ey
            have j := inj p M M (by omega) (by omega) k ey
            omega
          omega
        · show (if f p = some M then f M else f p) = some y
          rw [ite_eq_left k]
          exact ey
      · refine ⟨q,?_,?_⟩
        · have ne : q ≠ M := by
            intro i
            rw [i] at e
            exact k e
          omega
        · show (if f p = some M then f M else f p) = some q
          rw [ite_eq_right k]
          exact e
    have binj : ∀ p q r, p < M → q < M → b p = some r → b q = some r → p = q := by
      intro p q r hp hq e1 e2
      change (if f p = some M then f M else f p) = some r at e1
      change (if f q = some M then f M else f q) = some r at e2
      by_cases k : f p = some M
      · by_cases l : f q = some M
        · exact inj p q M (by omega) (by omega) k l
        · rw [ite_eq_left k] at e1
          rw [ite_eq_right l] at e2
          have j := inj M q r (by omega) (by omega) e1 e2
          omega
      · by_cases l : f q = some M
        · rw [ite_eq_right k] at e1
          rw [ite_eq_left l] at e2
          have j := inj p M r (by omega) (by omega) e1 e2
          omega
        · rw [ite_eq_right k] at e1
          rw [ite_eq_right l] at e2
          exact inj p q r (by omega) (by omega) e1 e2
    obtain ⟨t,T⟩ := ih b btot binj
    -- the map with M fixed
    let c : Nat → Option Nat := fun p => if p = M then some M else b p
    have cm : c M = some M := by
      show (if M = M then some M else b M) = some M
      simp
    have C : Part c (M+1) ([M]::t) := by
      constructor
      · intro w hw
        rcases List.mem_cons.mp hw with e | hw
        · exact ⟨M,[],e,cm⟩
        · refine loop_keep (T.loops w hw) ?_
          intro p hp
          have lt := part_lt T hw hp
          have ne : ¬p = M := by omega
          show (if p = M then some M else b p) = b p
          rw [ite_eq_right ne]
      · intro p
        rw [List.flatten_cons,List.count_append,T.once p]
        by_cases i : p = M
        · rw [i]
          simp
        · have z : [M].count p = 0 := count_none (by simp [i])
          rw [z]
          split <;> split <;> omega
    by_cases hit : ∃ x, x < M ∧ f x = some M
    · obtain ⟨x,hx,ex⟩ := hit
      have ne : M ≠ x := by omega
      have xM : ¬x = M := by omega
      obtain ⟨s,Z,_⟩ := swap C (show M < M+1 by omega) (show x < M+1 by omega) ne
      refine ⟨s,part_congr Z ?_⟩
      intro p hp
      by_cases i : p = M
      · rw [i,trade_a]
        show f M = (if x = M then some M else if f x = some M then f M else f x)
        rw [ite_eq_right xM,ite_eq_left ex]
      · by_cases j : p = x
        · rw [j,trade_b c ne,ex,cm]
        · rw [trade_o c i j]
          have no : ¬f p = some M := fun e => j (inj p x M hp (by omega) e ex)
          show f p = (if p = M then some M else if f p = some M then f M else f p)
          rw [ite_eq_right i,ite_eq_right no]
    · have top : f M = some M := by
        by_cases i : y = M
        · rw [i] at ey
          exact ey
        · exfalso
          obtain ⟨w,hw,yw⟩ := part_cover T (show y < M by omega)
          obtain ⟨z,zw,ez⟩ := loop_prev (T.loops w hw) yw
          have hz := part_lt T hw zw
          have no : ¬f z = some M := fun e => hit ⟨z,hz,e⟩
          change (if f z = some M then f M else f z) = some y at ez
          rw [ite_eq_right no] at ez
          have j := inj z M y (by omega) (by omega) ez ey
          omega
      refine ⟨[M]::t,part_congr C ?_⟩
      intro p hp
      show f p = (if p = M then some M else if f p = some M then f M else f p)
      by_cases i : p = M
      · rw [ite_eq_left i,i]
        exact top
      · have no : ¬f p = some M := fun e => hit ⟨p,by omega,e⟩
        rw [ite_eq_right i,ite_eq_right no]

/-! ## Length -/

theorem no_more {f : Nat → Option Nat} {N : Nat} {s t : List (List Nat)} (A : Part f N s)
    (B : Part f N t) : t.length ≤ s.length := by
  have k := budget t (s.map (fun v => v.headD 0)) (part_le B) (by
    intro w hw
    obtain ⟨a,l,e,_⟩ := B.loops w hw
    have aw : a ∈ w := by
      rw [e]
      exact List.mem_cons.mpr (Or.inl rfl)
    obtain ⟨v,hv,av⟩ := part_cover A (part_lt B hw aw)
    obtain ⟨c,m,e',_⟩ := A.loops v hv
    have cv : c ∈ v := by
      rw [e']
      exact List.mem_cons.mpr (Or.inl rfl)
    have all := loop_in (S := fun x => x ∈ w)
      (fun p hp q i => loop_go (B.loops w hw) i hp) (A.loops v hv) av aw
    have front : v.headD 0 = c := by
      rw [e'] <;> rfl
    exact ⟨c,all c cv,List.mem_map.mpr ⟨v,hv,front⟩⟩)
  rw [List.length_map] at k
  exact k

theorem same_length {f : Nat → Option Nat} {N : Nat} {s t : List (List Nat)}
    (A : Part f N s) (B : Part f N t) : s.length = t.length :=
  Nat.le_antisymm (no_more B A) (no_more A B)

/-! ## The turn at a crossing -/

section
open KT84.Genus (Posts At four stays ring)
variable {n : Nat} {R : Nat → Option Nat} {O U c : Nat → Nat}

theorem turn_rule (P : Posts n R O U c) {k : Nat} (hk : k < n) :
    (∀ p q, At O U k p → R p = some q → (p = 2*O k ∧ q = 2*U k) ∨
      (p = 2*U k ∧ q = 2*O k+1) ∨ (p = 2*O k+1 ∧ q = 2*U k+1) ∨
      (p = 2*U k+1 ∧ q = 2*O k)) ∨
    (∀ p q, At O U k p → R p = some q → (p = 2*O k ∧ q = 2*U k+1) ∨
      (p = 2*U k+1 ∧ q = 2*O k+1) ∨ (p = 2*O k+1 ∧ q = 2*U k) ∨
      (p = 2*U k ∧ q = 2*O k)) := by
  rcases P.turn k hk with ⟨a,b,c',d⟩ | ⟨a,b,c',d⟩
  · refine Or.inl ?_
    intro p q h e
    rcases four h with i | i | i | i <;> rw [i] at e
    · have j := Option.some.inj (a.symm.trans e)
      omega
    · have j := Option.some.inj (c'.symm.trans e)
      omega
    · have j := Option.some.inj (b.symm.trans e)
      omega
    · have j := Option.some.inj (d.symm.trans e)
      omega
  · refine Or.inr ?_
    intro p q h e
    rcases four h with i | i | i | i <;> rw [i] at e
    · have j := Option.some.inj (a.symm.trans e)
      omega
    · have j := Option.some.inj (c'.symm.trans e)
      omega
    · have j := Option.some.inj (d.symm.trans e)
      omega
    · have j := Option.some.inj (b.symm.trans e)
      omega

theorem total_at (P : Posts n R O U c) {k p : Nat} (hk : k < n) (h : At O U k p) :
    ∃ q, q < 4*n ∧ R p = some q := by
  obtain ⟨x,y,_⟩ := P.range k hk
  rcases P.turn k hk with ⟨a,b,c',d⟩ | ⟨a,b,c',d⟩
  · rcases four h with i | i | i | i <;> rw [i]
    · exact ⟨2*U k,by omega,a⟩
    · exact ⟨2*U k+1,by omega,c'⟩
    · exact ⟨2*O k+1,by omega,b⟩
    · exact ⟨2*O k,by omega,d⟩
  · rcases four h with i | i | i | i <;> rw [i]
    · exact ⟨2*U k+1,by omega,a⟩
    · exact ⟨2*U k,by omega,c'⟩
    · exact ⟨2*O k,by omega,d⟩
    · exact ⟨2*O k+1,by omega,b⟩

theorem turn_total (P : Posts n R O U c) {p : Nat} (hp : p < 4*n) :
    ∃ q, q < 4*n ∧ R p = some q := by
  obtain ⟨hk,s⟩ := P.back (p/2) (by omega)
  exact total_at P hk s

theorem turn_name (P : Posts n R O U c) {k q : Nat} (hk : k < n) (h : At O U k q) :
    c (q/2) = k := by
  obtain ⟨_,_,_,x,y⟩ := P.range k hk
  rcases h with i | i
  · rw [i]
    exact x
  · rw [i]
    exact y

theorem inj_at (P : Posts n R O U c) {k p p' q : Nat} (hk : k < n) (h : At O U k p)
    (h' : At O U k p') (e : R p = some q) (e' : R p' = some q) : p = p' := by
  have ne := (P.range k hk).2.2.1
  rcases turn_rule P hk with t | t
  · have a := t p q h e
    have b := t p' q h' e'
    omega
  · have a := t p q h e
    have b := t p' q h' e'
    omega

theorem turn_inj (P : Posts n R O U c) {p p' q : Nat} (hp : p < 4*n) (hp' : p' < 4*n)
    (e : R p = some q) (e' : R p' = some q) : p = p' := by
  obtain ⟨hk,s⟩ := P.back (p/2) (by omega)
  obtain ⟨hk',s'⟩ := P.back (p'/2) (by omega)
  have a := turn_name P hk (stays P hk s e)
  have b := turn_name P hk' (stays P hk' s' e')
  have same : c (p'/2) = c (p/2) := b.symm.trans a
  have h' : At O U (c (p/2)) p' := by
    rw [same] at s'
    exact s'
  exact inj_at P hk s h' e e'

theorem ring_lt {n p : Nat} (hp : p < 4*n) : ring n p < 4*n := by
  unfold ring
  repeat' split
  all_goals omega

theorem ring_inj {n p q : Nat} (hp : p < 4*n) (hq : q < 4*n) (h : ring n p = ring n q) :
    p = q := by
  unfold ring at h
  repeat' split at h
  all_goals omega

end

/-! ## The face map of a record -/

open KamuiKnot.Sphere (faceNext Diagram)
open KamuiKnot.Sphere.LabelRotation (R)
open KT84.LocalInventory (Occurs)

theorem face_ring {g : Diagram} (size : g.visits.length = 2*g.cw.length)
    (pos : 0 < g.cw.length) {p : Nat} (hp : p < 4*g.cw.length) :
    faceNext g p = R g (KT84.Genus.ring g.cw.length p) := by
  rw [KT84.Register25.arrow g (by omega),size,edge_ring pos hp]

theorem face_part {g : Diagram} (occ : Occurs g) (size : g.visits.length = 2*g.cw.length)
    (pos : 0 < g.cw.length) : ∃ t, Part (faceNext g) (4*g.cw.length) t := by
  obtain ⟨O,U,P⟩ := posts occ size
  apply exists_part
  · intro p hp
    rw [face_ring size pos hp]
    exact turn_total P (ring_lt hp)
  · intro p q r hp hq a b
    rw [face_ring size pos hp] at a
    rw [face_ring size pos hq] at b
    exact ring_inj hp hq (turn_inj P (ring_lt hp) (ring_lt hq) a b)

#print axioms exists_part
#print axioms same_length
#print axioms face_part
end KT84.Cycles
