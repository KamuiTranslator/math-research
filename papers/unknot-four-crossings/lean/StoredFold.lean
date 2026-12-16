import TwoExamined

namespace KT84.Lens
open H7.Raw H7.Raw.Local

set_option maxHeartbeats 1200000

/-- All remaining passages are outside the erased crossings. Their old
    labels can be sparse. No View of an erased word is assumed. -/
theorem compact_outside {w : Word} {lo : Diagram} {x y : Nat}
    (old : View lo w) (clear : Clear x y w)
    (bounds : ∀ v ∈ w, rank x y v.name ≤ crossings lo) :
    Base lo (erase x y w) := by
  have free := List.all_eq_true.mp clear
  have ne : ∀ v ∈ w, v.name ≠ x ∧ v.name ≠ y := by
    intro v hv
    exact of_decide_eq_true (free v hv)
  have er : erase x y w = w.map (renamed (rank x y)) := by
    unfold erase
    rw [List.filter_eq_self.mpr free]
  rw [er]
  refine ⟨⟨.chain old.1 (.relabel w (rank x y) ?_), ?_⟩,?_⟩
  · intro a ha b hb e
    exact rank_injective (ne a ha).1 (ne a ha).2 (ne b hb).1 (ne b hb).2 e
  · rw [List.length_map]
    exact old.2
  · intro v hv
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
    exact bounds u hu

theorem compact_one {w : Word} {lo : Diagram} {x : Nat}
    (low : View lo w) (outside : Clear x x w)
    (hx : x ≤ crossings lo + 1) (bounded : Bounded w (crossings lo + 1)) :
    Base lo (erase x x w) := by
  apply compact_outside low outside
  intro v hv
  have hne : v.name ≠ x ∧ v.name ≠ x :=
    of_decide_eq_true (List.all_eq_true.mp outside v hv)
  have h := bounded v hv
  unfold rank
  split <;> split <;> omega

theorem compact_two {w : Word} {lo : Diagram} {x y : Nat}
    (low : View lo w) (outside : Clear x y w) (xy : x ≠ y)
    (hx : x ≤ crossings lo + 2) (hy : y ≤ crossings lo + 2)
    (bounded : Bounded w (crossings lo + 2)) :
    Base lo (erase x y w) := by
  apply compact_outside low outside
  intro v hv
  have hne : v.name ≠ x ∧ v.name ≠ y :=
    of_decide_eq_true (List.all_eq_true.mp outside v hv)
  have h := bounded v hv
  unfold rank
  split <;> split <;> omega

/-- In a chart a transverse passage crosses a reference strand
    from one side to the other. The first Boolean indicates whether
    the reference strand lies above it. -/
def crossingSign (p leftBefore leftAfter : Bool) : Bool :=
  if p then (!leftBefore && leftAfter) else (leftBefore && !leftAfter)

theorem lens_turns (p a b r : Bool) (side : a ≠ b) :
    Digon p (crossingSign p a b) (crossingSign p b a) r := by
  apply (two_turns _ _ _ _).mpr
  cases a <;> cases b <;> cases p <;> first | contradiction | rfl

theorem curl {hi lo : Diagram} {w : Word} {x : Nat} {p h : Bool}
    (src : View hi (loopPair x p h ++ w))
    (low : View lo w) (outside : Clear x x w)
    (hx : x ≤ crossings lo + 1) (bounded : Bounded w (crossings lo + 1)) :
    Down hi lo := by
  have dst := compact_one low outside hx bounded
  refine Down.one (a := []) (b := w) (x := x) (p := p) (h := h)
    (Or.inr rfl) (by simp [Clear]) outside ?_ ?_
  · simpa using src
  · rw [erase_one]
    simpa [erase] using dst

/-- The outside tangle can meet the disk again immediately (b=[]).
    No survivor is needed between the two crossings on a single edge. -/
theorem lens_at_cut {hi lo : Diagram} {b c : Word} {x y : Nat}
    {p h k r : Bool}
    (src : View hi (pair x y p h k ++ b ++ mates x y p h k r ++ c))
    (low : View lo (b ++ c))
    (site : c ≠ [] ∨ b = []) (disk : Digon p h k r)
    (xy : x ≠ y) (cb : Clear x y b) (cc : Clear x y c)
    (hx : x ≤ crossings lo + 2) (hy : y ≤ crossings lo + 2)
    (bounded : Bounded (b ++ c) (crossings lo + 2)) : Down hi lo := by
  have outside : Clear x y (b ++ c) := by
    unfold Clear at cb cc ⊢
    simp [cb,cc]
  have dst := compact_two low outside xy hx hy bounded
  refine Down.two (a := []) (b := b) (c := c) (x := x) (y := y)
    (p := p) (h := h) (k := k) (r := r) xy ?_ disk (by simp [Clear]) cb cc ?_ ?_
  · exact site.imp_right (fun hb => ⟨rfl,hb⟩)
  · simpa using src
  · rw [erase_two]
    simpa [erase] using dst

theorem recut {d : Diagram} {u v : Word} (h : View d (u ++ v)) :
    View d (v ++ u) := by
  refine ⟨.chain h.1 (.cut u v),?_⟩
  rw [← h.2, List.length_append, List.length_append, Nat.add_comm]

theorem lens_from_disk {hi lo : Diagram} {b c : Word} {x y : Nat}
    {p a e r : Bool}
    (side : a ≠ e)
    (src : View hi (pair x y p (crossingSign p a e) (crossingSign p e a) ++ b ++
      mates x y p (crossingSign p a e) (crossingSign p e a) r ++ c))
    (low : View lo (b ++ c))
    (xy : x ≠ y) (cb : Clear x y b) (cc : Clear x y c)
    (hx : x ≤ crossings lo + 2) (hy : y ≤ crossings lo + 2)
    (bounded : Bounded (b ++ c) (crossings lo + 2)) : Down hi lo := by
  have face := lens_turns p a e r side
  by_cases site : c ≠ [] ∨ b = []
  · exact lens_at_cut src low site face xy cb cc hx hy bounded
  have empty : c = [] := by
    by_cases h : c = []
    · exact h
    · exact False.elim (site (Or.inl h))
  have nonempty : b ≠ [] := fun h => site (Or.inr h)
  subst c
  simp only [List.append_nil] at src low bounded
  have cut := recut src
  have other := (two_turns _ _ _ _).mp face
  cases r
  · refine lens_at_cut (b := []) (c := b) (x := x) (y := y) (p := !p)
      (h := crossingSign p a e) (k := crossingSign p e a) (r := false)
      ?_ ?_ (.inl nonempty) ((two_turns _ _ _ _).mpr other) xy (by simp [Clear]) cb hx hy ?_
    · simpa [mates] using cut
    · simpa using low
    · simpa using bounded
  · have cb' : Clear y x b := by
      apply List.all_eq_true.mpr
      intro v hv
      have hv' : v.name ≠ x ∧ v.name ≠ y :=
        of_decide_eq_true (List.all_eq_true.mp cb v hv)
      simp [survives, hv'.1, hv'.2]
    refine lens_at_cut (b := []) (c := b) (x := y) (y := x) (p := !p)
      (h := crossingSign p e a) (k := crossingSign p a e) (r := true)
      ?_ ?_ (.inl nonempty) ?_ (Ne.symm xy) (by simp [Clear]) cb' hy hx ?_
    · simpa [mates] using cut
    · simpa using low
    · apply (two_turns _ _ _ _).mpr
      rw [other, Bool.not_not]
    · simpa using bounded

end KT84.Lens
namespace KT84.Peel
open H7.Raw H7.Raw.Local KT84.Surface KT84.Guarded
open KT84.Kernel (same_refl)

/-- A new crossing gets the last positive label, for either height and
    either crossing hand. The word is cut immediately after the mark. -/
def tag (n : Nat) (p : Bool) : Int := if p then Int.ofNat (n+1) else Int.negSucc n
def sign (h : Bool) : Int := if h then 1 else -1
def mark (d : Diagram) (p h : Bool) : Diagram :=
  ⟨d.visits ++ [tag (crossings d) p,tag (crossings d) (!p)], d.hands ++ [sign h]⟩

def labelsOK (d : Diagram) :=
  ∀ z ∈ d.visits, 0 < z.natAbs ∧ z.natAbs ≤ crossings d

def visit (hands : List Int) (z : Int) : Visit :=
  ⟨z.natAbs,decide (z > 0),decide ((hands[z.natAbs-1]?.getD 0) > 0)⟩

private theorem hand_prefix {α : Type} (l r : List α) {i : Nat} (h : i < l.length) :
    (l ++ r)[i]? = l[i]? := by
  induction l generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (by simpa using h)

private theorem tip {α : Type} (l : List α) (x : α) : (l ++ [x])[l.length]? = some x := by
  induction l with
  | nil => rfl
  | cons a l ih => exact ih

theorem tag_abs (n : Nat) (p : Bool) : (tag n p).natAbs = n+1 := by
  cases p <;> rfl
theorem tag_over (n : Nat) (p : Bool) : decide (tag n p > 0) = p := by
  cases p <;> simp [tag]

theorem read_tip (d : Diagram) (p h : Bool) :
    visit (d.hands ++ [sign h]) (tag (crossings d) p) = ⟨crossings d + 1,p,h⟩ := by
  have idx : crossings d+1-1 = d.hands.length := by simp [crossings]
  simp only [visit,tag_abs,tag_over,idx,tip,Option.getD_some]
  cases h <;> rfl

theorem decode_mark (d : Diagram) (p h : Bool) (lab : labelsOK d) :
    decode (mark d p h) = decode d ++ loopPair (crossings d+1) p h := by
  change (d.visits ++ [tag (crossings d) p,tag (crossings d) (!p)]).map (visit (d.hands ++ [sign h])) =
    d.visits.map (visit d.hands) ++ _
  rw [List.map_append]
  have orig : d.visits.map (visit (d.hands ++ [sign h])) = d.visits.map (visit d.hands) := by
    apply List.map_congr_left
    intro z hz
    obtain ⟨pos,cap⟩ := lab z hz
    change z.natAbs ≤ d.hands.length at cap
    have bound : z.natAbs-1 < d.hands.length := by omega
    simp only [visit,hand_prefix d.hands [sign h] bound]
  rw [orig]
  simp only [List.map_cons,List.map_nil,read_tip,loopPair]

theorem peel (d : Diagram) (p h : Bool) (lab : labelsOK d)
    (size : d.visits.length = 2*crossings d) : Down (mark d p h) d := by
  have n : (decode d).length = 2*crossings d := by simpa [decode] using size
  have bounded : Bounded (decode d) (crossings d) := by
    intro u hu
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hu
    exact (lab z hz).2
  have clear : Clear (crossings d+1) (crossings d+1) (decode d) := by
    apply List.all_eq_true.mpr
    intro u hu
    have h₁ := bounded u hu
    unfold survives
    apply decide_eq_true
    omega
  have orig := literal (decode_mark d p h lab)
    (show (decode d ++ loopPair (crossings d+1) p h).length = 2*crossings (mark d p h) by
      simp only [List.length_append,n,loopPair,List.length_cons,List.length_nil,mark,crossings]
      omega)
  exact KT84.Lens.curl (KT84.Lens.recut orig) (literal rfl n) clear (Nat.le_refl _)
    (fun u hu => Nat.le_succ_of_le (bounded u hu))

/-- If the low parent triangle is checked once, any high output which the
    mechanical swap has identified as its marked extension folds by a
    verified single downward I. Both low endpoints have independent Valid. -/
theorem third_folds {rows : List Cell} {d q dest : Cell} {a b c : Nat} {p h : Bool}
    (face : KT84.Kernel.triangle d.val a b c = true)
    (out : KT84.Kernel.output d.val a b c = q.val)
    (matchDest : Same (mark q.val p h) dest.val)
    (lab : labelsOK q.val) (size : q.val.visits.length = 2*crossings q.val)
    (pre : Examined relation (kept rows) d.val) (height : crossings d.val = 86) :
    crossings dest.val = 87 ∧ ∃ z, relation.lower dest.val z ∧ kept rows z := by
  have side : relation.third d.val q.val :=
    ⟨d.property,q.property,.inl ⟨d.val,a,b,c,d.property,same_refl _,face,out.symm ▸ q.property,
      out.symm ▸ same_refl q.val⟩⟩
  have qheight : crossings q.val = 86 := by rw [← out]; exact height
  have stored : kept rows q.val := by
    rcases pre.2 _ side with yes | extra
    · exact yes
    · have wrong := extra.1
      omega
  have count := matchDest.2
  have card : crossings (mark q.val p h) = crossings q.val+1 := by simp [mark,crossings]
  exact ⟨by omega,q.val,⟨dest.property,q.property,down_orbit matchDest (same_refl _)
    (peel q.val p h lab size)⟩,stored⟩

end KT84.Peel

namespace KamuiKnot.Sphere.MarkLocal
open KamuiKnot.Sphere

def extend (g : Diagram) (u v : Visit) (h : Bool) : Diagram :=
  ⟨g.visits ++ [u,v],g.cw ++ [h]⟩

def mate (w p : Nat) := if p % 2 = 1 then (p+1)%w else (p+w-1)%w
def localMate (p : Nat) := if p % 2 = 1 then p+1 else p-1

theorem mate_interior {p w : Nat} (start : 0 < p) (stop : p+1 < w) :
    mate w p = localMate p := by
  by_cases odd : p%2 = 1
  · simp [mate,localMate,odd,Nat.mod_eq_of_lt stop]
  · have eq : p+w-1 = p-1+w := by omega
    have bound : p-1 < w := by omega
    simp [mate,localMate,odd,eq,Nat.mod_eq_of_lt bound]

theorem lookup_prefix {α : Type} (l r : List α) (i : Nat) (hi : i < l.length) :
    segLookup (l ++ r) i = segLookup l i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x l ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (by simpa using hi)

theorem lookup_mem {α : Type} {l : List α} {i : Nat} {v : α} (h : segLookup l i = some v) : v ∈ l := by
  induction l generalizing i with
  | nil => simp [segLookup] at h
  | cons a l ih =>
    cases i with
    | zero =>
      have eq : a = v := Option.some.inj h
      simp [eq]
    | succ i => exact List.mem_cons_of_mem _ (ih h)

theorem find_local (l : List Visit) (n : Nat) (s : Bool) (a b : Visit)
    (na : a.label ≠ n) (nb : b.label ≠ n) (i : Nat) :
    segFindVisit n s (l ++ [a,b]) i = segFindVisit n s l i := by
  induction l generalizing i with
  | nil => simp [segFindVisit,segVisitMatches,na,nb]
  | cons v l ih => simp only [List.cons_append,segFindVisit,ih]

def leave (g : Diagram) (j : Nat) : Option Nat := do
  let v ← segLookup g.visits (j/2)
  let bit ← segLookup g.cw (v.label-1)
  let over ← segFindVisit v.label true g.visits 0
  let under ← segFindVisit v.label false g.visits 0
  let oi := 2*over
  let ui := 2*under
  if bit then segRotate oi ui (oi+1) (ui+1) j else segRotate oi (ui+1) (oi+1) ui j

theorem face_formula (g : Diagram) (p : Nat) :
    faceNext g p = (if p ≥ 2*g.visits.length then none else leave g (mate (2*g.visits.length) p)) :=
  rfl

/-- A disjoint old port still makes exactly the same face turn under either
    handedness of the new mark. The predicate excludes the traversal seam. -/
theorem face_local (g : Diagram) (u v : Visit) (h : Bool) (p : Nat)
    (labels : ∀ a ∈ g.visits, a.label ≤ g.cw.length)
    (hu : g.cw.length < u.label) (hv : g.cw.length < v.label)
    (nonempty : 0 < g.cw.length) (start : 0 < p) (stop : p+1 < 2*g.visits.length) :
    faceNext (extend g u v h) p = faceNext g p := by
  have bigger : 2*g.visits.length ≤ 2*(extend g u v h).visits.length := by
    simp only [extend,List.length_append,List.length_cons,List.length_nil]
    omega
  have hi : p+1 < 2*(extend g u v h).visits.length := by omega
  have h₁ : ¬p ≥ 2*(extend g u v h).visits.length := by omega
  have h₂ : ¬p ≥ 2*g.visits.length := by omega
  rw [face_formula,face_formula,ite_eq_right h₁,ite_eq_right h₂,mate_interior start hi,mate_interior start stop]
  let j := localMate p
  have inside : j/2 < g.visits.length := by
    dsimp [j,localMate]
    split <;> omega
  change leave (extend g u v h) j = leave g j
  unfold leave
  simp only [extend,lookup_prefix g.visits [u,v] _ inside]
  cases hit : segLookup g.visits (j/2) with
  | none => rfl
  | some a =>
    have bound := labels a (lookup_mem hit)
    have idx : a.label-1 < g.cw.length := by omega
    have na : u.label ≠ a.label := by omega
    have nb : v.label ≠ a.label := by omega
    simp [lookup_prefix g.cw [h] _ idx,find_local g.visits a.label true u v na nb,
      find_local g.visits a.label false u v na nb]

end KamuiKnot.Sphere.MarkLocal

namespace KT84.RemoteIII
open H7.Raw H7.Raw.Local KT84.Kernel KT84.Surface KT84.Guarded

def extend (d : Diagram) (u v h : Int) : Diagram := ⟨d.visits ++ [u,v],d.hands ++ [h]⟩
def perm (d : Diagram) (a b c i : Nat) := exch d a (exch d b (exch d c i))

theorem read_prefix {α : Type} (l r : List α) {i : Nat} (h : i < l.length) :
    (l ++ r)[i]? = l[i]? := by
  induction l generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (by simpa using h)

theorem read_suffix {α : Type} (l r : List α) (i : Nat) :
    (l ++ r)[l.length+i]? = r[i]? := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simpa only [List.cons_append,List.length_cons,Nat.succ_add,List.getElem?_cons_succ] using ih

theorem old_after (d : Diagram) (u v h : Int) {a : Nat} (ha : a+1 < d.visits.length) :
    after (extend d u v h) a = after d a := by
  have hb : a+1 < (extend d u v h).visits.length := by simp only [extend,List.length_append,List.length_cons,List.length_nil]; omega
  rw [after,Nat.mod_eq_of_lt hb,after,Nat.mod_eq_of_lt ha]

theorem old_perm (d : Diagram) (u v h : Int) {a b c : Nat} (i : Nat)
    (ha : a+1 < d.visits.length) (hb : b+1 < d.visits.length) (hc : c+1 < d.visits.length) :
    perm (extend d u v h) a b c i = perm d a b c i := by
  have single {k : Nat} (hk : k+1 < d.visits.length) (j : Nat) :
      exch (extend d u v h) k j = exch d k j := by
    have ends := old_after d u v h hk
    by_cases head : j = k
    · simp [exch, head, ends]
    · by_cases tail : j = after d k
      · simp [exch, ends, head, tail]
      · simp [exch, ends, head, tail]
  unfold perm
  rw [single hc, single hb, single ha]

theorem exchange_inside (d : Diagram) {a i : Nat} (h : a+1 < d.visits.length)
    (hi : i < d.visits.length) : exch d a i < d.visits.length := by
  simp only [exch,after,Nat.mod_eq_of_lt h]
  split <;> first | assumption | omega | split <;> omega

theorem exchange_outside (d : Diagram) {a i : Nat} (h : a+1 < d.visits.length)
    (hi : d.visits.length ≤ i) : exch d a i = i := by
  have n₁ : i ≠ a := by omega
  have n₂ : i ≠ a+1 := by omega
  simp [exch,after,Nat.mod_eq_of_lt h,n₁,n₂]

/-- Three non-wrapping old traversal edges exchange exactly the same
    six positions after a new pair is appended. The two added visits
    stay in order. This is an identity of the actual flip3 implementation. -/
theorem commute (d : Diagram) (u v h : Int) {a b c : Nat}
    (ha : a+1 < d.visits.length) (hb : b+1 < d.visits.length) (hc : c+1 < d.visits.length) :
    flip3 (extend d u v h) a b c = extend (flip3 d a b c) u v h := by
  let ext := extend d u v h
  let n := d.visits.length
  let F := fun i => get ext (perm ext a b c i)
  have pre : (List.range n).map F = (flip3 d a b c).visits := by
    apply List.map_congr_left
    intro i hi
    have bound : i < d.visits.length := List.mem_range.mp hi
    have ix := exchange_inside d ha (exchange_inside d hb (exchange_inside d hc bound))
    change get (extend d u v h) (perm (extend d u v h) a b c i) = _
    rw [old_perm d u v h i ha hb hc]
    exact congrArg (fun o : Option Int => o.getD 0) (read_prefix d.visits [u,v] ix)
  have post (i : Nat) : F (n+i) = ([u,v][i]?).getD 0 := by
    have bound : d.visits.length ≤ n+i := Nat.le_add_right _ _
    change get (extend d u v h) (perm (extend d u v h) a b c (n+i)) = _
    rw [old_perm d u v h _ ha hb hc]
    simp only [perm,exchange_outside d hc bound,exchange_outside d hb bound,exchange_outside d ha bound]
    exact congrArg (fun o : Option Int => o.getD 0) (read_suffix d.visits [u,v] i)
  have len : ext.visits.length = n+2 := by simp [ext,extend,n]
  have visits : (List.range ext.visits.length).map F = (flip3 d a b c).visits ++ [u,v] := by
    rw [len,List.range_succ,List.range_succ]
    simp only [List.map_append,List.map_cons,List.map_nil,pre]
    have h₀ : F n = u := post 0
    have h₁ : F (n+1) = v := post 1
    simp [h₀,h₁,List.append_assoc]
  exact congrArg (fun vs => Diagram.mk vs (d.hands ++ [h])) visits

end KT84.RemoteIII
namespace KT84.ProjectIII
open H7.Raw H7.Raw.Local KT84.Surface KT84.Guarded KT84.Kernel
open KT84.Peel (mark tag sign labelsOK)

def Interior (d : Diagram) (p : Nat) : Prop := 0 < p ∧ p+1 < 2*d.visits.length
def linearEdge (p : Nat) := if p%2 = 1 then p/2 else p/2-1

theorem edge_local {p n : Nat} (h : 0 < p) (bound : p+1 < 2*n) :
    edgeAt n p = linearEdge p ∧ linearEdge p+1 < n := by
  by_cases odd : p%2 = 1
  · simp only [edgeAt,linearEdge,ite_eq_left odd,true_and]
    omega
  · have pos : 0 < p/2 := by omega
    have eq : p/2+n-1 = p/2-1+n := by omega
    have lt : p/2-1 < n := by omega
    simp [edgeAt,linearEdge,odd,eq,Nat.mod_eq_of_lt lt] <;> omega

theorem edge_mark {d : Diagram} {p : Nat} (inside : Interior d p) (s h : Bool) :
    edgeAt (mark d s h).visits.length p = edgeAt d.visits.length p := by
  have high : p+1 < 2*(mark d s h).visits.length := by
    simp only [mark,List.length_append,List.length_cons,List.length_nil]
    have old := inside.2
    omega
  exact (edge_local inside.1 high).1.trans (edge_local inside.1 inside.2).1.symm

theorem face_mark {d : Diagram} {p : Nat} (inside : Interior d p) (s h : Bool)
    (lab : labelsOK d) (positive : 0 < crossings d) :
    KamuiKnot.Sphere.faceNext (diagram (mark d s h)) p = KamuiKnot.Sphere.faceNext (diagram d) p := by
  let U : KamuiKnot.Sphere.Visit := ⟨(tag (crossings d) s).natAbs,decide (0 < tag (crossings d) s)⟩
  let V : KamuiKnot.Sphere.Visit := ⟨(tag (crossings d) (!s)).natAbs,decide (0 < tag (crossings d) (!s))⟩
  have ds : diagram (mark d s h) = KamuiKnot.Sphere.MarkLocal.extend (diagram d) U V (decide (sign h < 0)) := by
    simp [diagram,mark,U,V,KamuiKnot.Sphere.MarkLocal.extend]
  rw [ds]
  apply KamuiKnot.Sphere.MarkLocal.face_local
  · intro a ha
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
    simpa [diagram,crossings] using (lab z hz).2
  · cases s <;> simp [U,diagram,KT84.Peel.tag_abs,crossings]
  · cases s <;> simp [V,diagram,KT84.Peel.tag_abs,crossings]
  · simpa [diagram,crossings] using positive
  · exact inside.1
  · simpa [diagram] using inside.2

theorem after_mark {d : Diagram} {a : Nat} (s h : Bool) (ha : a+1 < d.visits.length) :
    after (mark d s h) a = after d a :=
  KT84.RemoteIII.old_after d _ _ _ ha

theorem get_mark {d : Diagram} {i : Nat} (s h : Bool) (hi : i < d.visits.length) :
    get (mark d s h) i = get d i :=
  congrArg (fun o : Option Int => o.getD 0) (KT84.RemoteIII.read_prefix d.visits _ hi)

theorem height_mark {d : Diagram} {a : Nat} (s h : Bool) (ha : a+1 < d.visits.length) :
    height (mark d s h) a = height d a := by
  have h₀ : a < d.visits.length := by omega
  have h₁ : after d a < d.visits.length := by simpa [after,Nat.mod_eq_of_lt ha] using ha
  simp only [height,after_mark s h ha,get_mark s h h₀,get_mark s h h₁]

theorem edge_bound {d : Diagram} {p : Nat} (hp : Interior d p) : edgeAt d.visits.length p+1 < d.visits.length := by
  have e := edge_local hp.1 hp.2
  rw [e.1]
  exact e.2

theorem visit_bound {d : Diagram} {p : Nat} (hp : Interior d p) : p/2 < d.visits.length := by
  have h := hp.2
  omega

/-- Equality in both directions. A triangle on the marked diagram
    disjoint from the seam yields a low triangle with the same darts. -/
theorem triangle_eq {d : Diagram} {p q r : Nat} (s h : Bool)
    (lab : labelsOK d) (positive : 0 < crossings d)
    (hp : Interior d p) (hq : Interior d q) (hr : Interior d r) :
    triangle (mark d s h) p q r = triangle d p q r := by
  simp only [triangle,face_mark hp s h lab positive,face_mark hq s h lab positive,
    face_mark hr s h lab positive,edge_mark hp s h,edge_mark hq s h,edge_mark hr s h,
    get_mark s h (visit_bound hp),get_mark s h (visit_bound hq),get_mark s h (visit_bound hr),
    after_mark s h (edge_bound hp),after_mark s h (edge_bound hq),after_mark s h (edge_bound hr),
    height_mark s h (edge_bound hp),height_mark s h (edge_bound hq),height_mark s h (edge_bound hr)]

theorem output_eq {d : Diagram} {p q r : Nat} (s h : Bool)
    (hp : Interior d p) (hq : Interior d q) (hr : Interior d r) :
    output (mark d s h) p q r = mark (output d p q r) s h := by
  unfold output
  rw [edge_mark hp s h,edge_mark hq s h,edge_mark hr s h]
  exact KT84.RemoteIII.commute d _ _ _ (edge_bound hp) (edge_bound hq) (edge_bound hr)

theorem fold {rows : List Cell} {d dest : Cell} {p q r : Nat} (s h : Bool)
    (lab : labelsOK d.val) (rank : crossings d.val = 86)
    (hp : Interior d.val p) (hq : Interior d.val q) (hr : Interior d.val r)
    (highFace : triangle (mark d.val s h) p q r = true)
    (landing : Same (output (mark d.val s h) p q r) dest.val)
    (vq : Valid (output d.val p q r)) (lq : labelsOK (output d.val p q r))
    (size : (output d.val p q r).visits.length = 2*crossings (output d.val p q r))
    (parent : Examined relation (kept rows) d.val) :
    crossings dest.val = 87 ∧ ∃ z, relation.lower dest.val z ∧ kept rows z := by
  rw [triangle_eq s h lab (by omega) hp hq hr] at highFace
  rw [output_eq s h hp hq hr] at landing
  exact KT84.Peel.third_folds (d := d) (q := ⟨output d.val p q r,vq⟩) (dest := dest)
    highFace rfl landing lq size parent rank

end KT84.ProjectIII
namespace KT84.StoredFold
open H7.Raw H7.Raw.Local KT84.Surface KT84.Guarded KT84.Kernel KT84.ProjectIII
open KT84.Peel (labelsOK mark peel)
open KT84.UndoSwap (σ switch_bounded)
open KT84.Equivalence (same_sym same_trans)

def StoredSide (rows : List Cell) (a : Diagram) :=
  ∀ p q r : Nat, triangle a p q r = true → ∃ z, kept rows z ∧ Same (output a p q r) z

theorem span {d : Diagram} (v : Valid d) (pos : 0<crossings d) :
    d.visits.length=2*crossings d := by
  obtain ⟨_,table,ok⟩ := v
  have inc := (KamuiKnot.Sphere.check_sound _ _ ok).1
  have nz : (diagram d).cw.length ≠ 0 := by simpa [diagram,crossings] using Nat.ne_of_gt pos
  simp [KamuiKnot.Sphere.incidenceOK,nz] at inc
  simpa [diagram,crossings] using inc.1.1.1.1

theorem flip_labels {d : Diagram} {a b c : Nat} (lab : labelsOK d)
    (ha : a<d.visits.length) (hb : b<d.visits.length) (hc : c<d.visits.length) :
    labelsOK (flip3 d a b c) := by
  intro z hz
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
  have inner : σ d a b c i < d.visits.length :=
    switch_bounded ha (switch_bounded hb (switch_bounded hc (List.mem_range.mp hi)))
  have bound := lab _ (List.mem_of_getElem? (List.getElem?_eq_getElem inner))
  change 0 < (KT84.Kernel.get d (σ d a b c i)).natAbs ∧ (KT84.Kernel.get d (σ d a b c i)).natAbs ≤ crossings d
  simpa only [KT84.Kernel.get,List.getElem?_eq_getElem inner,Option.getD_some] using bound

theorem scanned {rows : List Cell} {a : Diagram} {ys : List Diagram}
    (checked : KT84.Side07.scan a ys=true)
    (targets : ∀ u ∈ ys, ∃ z, kept rows z ∧ Same u z) : StoredSide rows a :=
  fun _ _ _ ok => targets _ (KT84.Side07.sound checked ok)

/-- Fold an interior high triangle via the stored 86 representative, in a
    different cut and naming if needed. The unmarked triangle output is
    never promoted to a Cell. Both guarded endpoints are independently valid. -/
theorem fold {rows : List Cell} {a d dest : Cell} {p q r : Nat} (s h : Bool)
    (base : Same d.val a.val) (stored : StoredSide rows a.val)
    (rank : crossings d.val=86)
    (hp : Interior d.val p) (hq : Interior d.val q) (hr : Interior d.val r)
    (ok : triangle (mark d.val s h) p q r = true)
    (landing : Same (output (mark d.val s h) p q r) dest.val) :
    crossings dest.val=87 ∧ ∃ z, relation.lower dest.val z ∧ kept rows z := by
  have pos : 0<crossings d.val := by omega
  have lab : labelsOK d.val := KT84.Inventory.labels d.property
  rw [triangle_eq s h lab pos hp hq hr] at ok
  rw [output_eq s h hp hq hr] at landing
  obtain ⟨i,j,k,moved,eq⟩ := KT84.TriangleCarry.carried d.property a.property base ok
  obtain ⟨z,kz,zs⟩ := stored i j k moved
  let q0 := output d.val p q r
  have names : labelsOK q0 := flip_labels lab
    (Nat.lt_of_succ_lt (KT84.ProjectIII.edge_bound hp))
    (Nat.lt_of_succ_lt (KT84.ProjectIII.edge_bound hq))
    (Nat.lt_of_succ_lt (KT84.ProjectIII.edge_bound hr))
  have size : q0.visits.length=2*crossings q0 := by simpa [q0,output,flip3,crossings] using span d.property pos
  have rv : relation.lower dest.val z :=
    ⟨dest.property,kz.1,down_orbit landing (same_trans eq zs) (peel q0 s h names size)⟩
  have count := landing.2
  have high : crossings (mark q0 s h) = crossings d.val+1 := by simp [q0,mark,output,flip3,crossings]
  have level : crossings dest.val = crossings d.val+1 := count.symm.trans high
  exact ⟨by omega,z,rv,kz⟩

#print axioms span
#print axioms flip_labels
#print axioms scanned
#print axioms fold
end KT84.StoredFold
