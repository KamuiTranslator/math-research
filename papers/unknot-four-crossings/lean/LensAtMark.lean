import Bottom09

namespace KT84.LensAtMark
open H7.Raw H7.Raw.Local KT84.StartDown KT84.Down08 KT84.Guarded

def old (a b : Visit) (w : Word) := b :: (w ++ [a])
def hi (u v a b : Visit) (w : Word) := u :: v :: old a b w
def touches (m : Nat) (e : Arc) := e.1.name=m ∨ e.2.name=m

theorem arcs (u v a b : Visit) (w : Word) :
    ring (hi u v a b w) = (u,v) :: (v,b) :: (trail b (w++[a]) ++ [(a,u)]) := by
  change (u,v) :: (v,b) :: trail b ((w++[a]) ++ [u]) = _
  rw [List.append_assoc]
  change (u,v) :: (v,b) :: trail b (w++a::[u]) = _
  rw [trail_split b a w [u]] <;> rfl

theorem old_arc (a b : Visit) (w : Word) : (a,b) ∈ ring (old a b w) := by
  change (a,b) ∈ trail b ((w++[a])++[b])
  rw [List.append_assoc]
  change (a,b) ∈ trail b (w++a::[b])
  rw [trail_split b a w [b]]
  simp [trail]

theorem classify {a b u v : Visit} {w : Word} {m : Nat} {e : Arc}
    (fresh : ∀ z ∈ old a b w, z.name ≠ m)
    (diff : u.over ≠ v.over) (eq : e.1.over = e.2.over)
    (used : touches m e) (he : e ∈ ring (hi u v a b w)) :
    e = (v,b) ∨ e = (a,u) := by
  rw [arcs] at he
  simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|inner|rfl
  · exact False.elim (diff eq)
  · exact .inl rfl
  · obtain ⟨left,right⟩ := trail_vertices (u:=e.1) (v:=e.2) inner
    exact (used.elim (fresh _ left) (fresh _ right)).elim
  · exact .inr rfl

/-- The order of the two RII sides is unrestricted. In a valid lens
    using the new crossing the only possible sides flank the marked
    pair, and the old edge exposed by deletion has equal labels. -/
theorem alignment {a b u v : Visit} {w : Word} {m : Nat} {e j : Arc}
    (fresh : ∀ z ∈ old a b w, z.name ≠ m) (um : u.name=m) (vm : v.name=m)
    (op : u.over ≠ v.over) (he : e ∈ ring (hi u v a b w)) (hj : j ∈ ring (hi u v a b w))
    (site : lens e j) (used : touches m e) :
    ((e=(v,b) ∧ j=(a,u)) ∨ (e=(a,u) ∧ j=(v,b))) ∧
    a.name=b.name ∧ a.over=u.over ∧ b.over=v.over := by
  have na : a.name ≠ m := fresh a (by simp [old])
  have nb : b.name ≠ m := fresh b (by simp [old])
  obtain ⟨height,ht,opposite,hand,matchNames⟩ := site
  have marked : touches m j := by unfold touches at *; grind
  have candidates := classify fresh op height used he
  have others := classify fresh op ht marked hj
  rcases candidates with rfl|rfl <;> rcases others with rfl|rfl <;>
    simp_all [touches] <;> grind

theorem keep_filter {a b u v : Visit} {w : Word} {m : Nat} {e j : Arc}
    (fresh : ∀ z ∈ old a b w, z.name ≠ m) (um : u.name=m) (vm : v.name=m)
    (op : u.over ≠ v.over) (he : e ∈ ring (hi u v a b w)) (hj : j ∈ ring (hi u v a b w))
    (site : lens e j) (used : touches m e) :
    cutOut e (hi u v a b w) = cutOut (a,b) (old a b w) := by
  obtain ⟨ways,same,_,_⟩ := alignment fresh um vm op he hj site used
  have filtered (s t : Nat) (order : (s=m ∧ t=b.name) ∨ (t=m ∧ s=b.name)) :
      (old a b w).filter (survives s t) = (old a b w).filter (survives a.name b.name) := by
    apply List.filter_congr
    intro z hz
    rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [survives,fresh z hz,same]
  rcases ways with ⟨rfl,_⟩|⟨rfl,_⟩
  · simp only [cutOut,hi,List.filter_cons,vm,um,survives,ne_eq,not_true_eq_false,false_and,
      decide_false,Bool.false_eq_true,ite_false]
    exact filtered _ _ (.inl ⟨rfl,rfl⟩)
  · have done' := filtered _ _ (Or.inr ⟨um,same⟩)
    unfold cutOut hi
    simp [survives,um,vm] at done' ⊢
    exact done'

theorem adequate_overlap {rows : List Cell} {a b u v : Visit} {w : Word} {m : Nat} {e j : Arc}
    (parent : Adequate rows (old a b w))
    (fresh : ∀ z ∈ old a b w, z.name ≠ m) (um : u.name=m) (vm : v.name=m)
    (op : u.over ≠ v.over) (he : e ∈ ring (hi u v a b w)) (hj : j ∈ ring (hi u v a b w))
    (site : lens e j) (used : touches m e) : Good rows (cutOut e (hi u v a b w)) := by
  rw [keep_filter fresh um vm op he hj site used]
  exact parent _ (old_arc a b w) (.inl (alignment fresh um vm op he hj site used).2.1)

#print axioms alignment
#print axioms keep_filter
#print axioms adequate_overlap
end KT84.LensAtMark
