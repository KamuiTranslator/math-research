import Segment

/- KT03 R18 K81. Words only. If the word of e, cut at a suitable place,
   starts with a kink or with one strand of a lens, and the rest is the
   word of d, then Down e d. No picture appears in this file. -/
namespace KT84.Actual
open H7.Raw H7.Raw.Local KT84.Surface
set_option maxHeartbeats 4000000

theorem base_erase {d : Diagram} {x y : Nat} {c : Word} (clear : Clear x y c)
    (rest : Orbit (decode d) c) (len : c.length = 2*crossings d)
    (cap : ∀ v ∈ c, rank x y v.name ≤ crossings d) : Base d (erase x y c) := by
  have keep := List.all_eq_true.mp clear
  have er : erase x y c = c.map (renamed (rank x y)) := by
    unfold erase
    rw [List.filter_eq_self.mpr keep]
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [er]
    refine Orbit.chain rest (Orbit.relabel c _ ?_)
    intro u hu v hv eq
    have a : u.name ≠ x ∧ u.name ≠ y := of_decide_eq_true (keep u hu)
    have b : v.name ≠ x ∧ v.name ≠ y := of_decide_eq_true (keep v hv)
    exact rank_injective a.1 a.2 b.1 b.2 eq
  · rw [keep_length clear]
    exact len
  · intro v hv
    rw [er] at hv
    obtain ⟨u,hu,e⟩ := List.mem_map.mp hv
    rw [← e]
    exact cap u hu

/-- I. -/
theorem loop_down {d e : Diagram} {c : Word} {x : Nat} {p h : Bool}
    (same : Orbit (decode e) (loopPair x p h ++ c)) (clear : Clear x x c)
    (bound : Bounded (loopPair x p h ++ c) (crossings e))
    (rest : Orbit (decode d) c) (size : crossings e = crossings d + 1)
    (len : c.length = 2*crossings d) : Down e d := by
  have keep := List.all_eq_true.mp clear
  have bx : x ≤ crossings e := bound ⟨x,p,h⟩ (by simp [loopPair])
  refine Down.one (a := []) (b := c) (x := x) (p := p) (h := h) (Or.inr rfl) rfl clear ?_ ?_
  · refine ⟨same,?_⟩
    show (loopPair x p h ++ c).length = 2*crossings e
    rw [List.length_append,show (loopPair x p h).length = 2 from rfl]
    omega
  · have er : erase x x ([] ++ loopPair x p h ++ c) = erase x x c := by
      rw [erase_one] <;> rfl
    rw [er]
    apply base_erase clear rest len
    intro v hv
    have n : v.name ≠ x ∧ v.name ≠ x := of_decide_eq_true (keep v hv)
    have b : v.name ≤ crossings e := bound v (List.mem_append_right _ hv)
    unfold rank
    split <;> split <;> omega

theorem clear_both {x y : Nat} {a b : Word} (ha : Clear x y a) (hb : Clear x y b) :
    Clear x y (a ++ b) := by
  refine List.all_eq_true.mpr ?_
  intro v hv
  rcases List.mem_append.mp hv with h | h
  · exact List.all_eq_true.mp ha v h
  · exact List.all_eq_true.mp hb v h

theorem clear_swap {x y : Nat} {a : Word} (ha : Clear x y a) : Clear y x a := by
  refine List.all_eq_true.mpr ?_
  intro v hv
  have k : v.name ≠ x ∧ v.name ≠ y := of_decide_eq_true (List.all_eq_true.mp ha v hv)
  exact decide_eq_true ⟨k.2,k.1⟩

theorem erase_both (x y : Nat) (a b : Word) :
    erase x y (a ++ b) = erase x y a ++ erase x y b := by
  unfold erase
  rw [List.filter_append,List.map_append]

theorem mates_length (x y : Nat) (p h k r : Bool) : (mates x y p h k r).length = 2 := by
  cases r <;> rfl

theorem lens_core {d e : Diagram} {b c : Word} {x y : Nat} {p h k r : Bool}
    (diff : x ≠ y) (hk : k = !h) (site : c ≠ [] ∨ b = [])
    (cb : Clear x y b) (cc : Clear x y c)
    (same : Orbit (decode e) (pair x y p h k ++ b ++ mates x y p h k r ++ c))
    (bound : Bounded (pair x y p h k ++ b ++ mates x y p h k r ++ c) (crossings e))
    (rest : Orbit (decode d) (b ++ c)) (size : crossings e = crossings d + 2)
    (len : (b ++ c).length = 2*crossings d) : Down e d := by
  have clear := clear_both cb cc
  have keep := List.all_eq_true.mp clear
  have bx : x ≤ crossings e := bound ⟨x,p,h⟩ (by simp [pair])
  have by' : y ≤ crossings e := bound ⟨y,p,k⟩ (by simp [pair])
  have site' : c ≠ [] ∨ (([] : Word) = [] ∧ b = []) := by
    rcases site with s | s
    · exact Or.inl s
    · exact Or.inr ⟨rfl,s⟩
  refine Down.two (a := []) (b := b) (c := c) (x := x) (y := y) (p := p) (h := h)
    (k := k) (r := r) diff site' ((two_turns p h k r).mpr hk) rfl cb cc ?_ ?_
  · refine ⟨same,?_⟩
    show (pair x y p h k ++ b ++ mates x y p h k r ++ c).length = 2*crossings e
    rw [List.length_append] at len
    rw [List.length_append,List.length_append,List.length_append,mates_length,
      show (pair x y p h k).length = 2 from rfl]
    omega
  · have er : erase x y ([] ++ pair x y p h k ++ b ++ mates x y p h k r ++ c) =
        erase x y (b ++ c) := by
      rw [erase_two,erase_both] <;> rfl
    rw [er]
    apply base_erase clear rest len
    intro v hv
    have n : v.name ≠ x ∧ v.name ≠ y := of_decide_eq_true (keep v hv)
    have q : v.name ≤ crossings e := by
      apply bound v
      rcases List.mem_append.mp hv with z | z
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ z))
      · exact List.mem_append_right _ z
    unfold rank
    split <;> split <;> omega

/-- II. When nothing follows the second strand, start at that strand. -/
theorem lens_down {d e : Diagram} {b c : Word} {x y : Nat} {p h r : Bool}
    (diff : x ≠ y) (cb : Clear x y b) (cc : Clear x y c)
    (same : Orbit (decode e) (pair x y p h (!h) ++ b ++ mates x y p h (!h) r ++ c))
    (bound : Bounded (pair x y p h (!h) ++ b ++ mates x y p h (!h) r ++ c) (crossings e))
    (rest : Orbit (decode d) (b ++ c)) (size : crossings e = crossings d + 2)
    (len : (b ++ c).length = 2*crossings d) : Down e d := by
  by_cases z : c = []
  · subst z
    rw [List.append_nil] at same bound rest len
    have turn' : Orbit (decode e)
        (mates x y p h (!h) r ++ (pair x y p h (!h) ++ b)) :=
      Orbit.chain same (Orbit.cut _ _)
    have cap : Bounded (mates x y p h (!h) r ++ (pair x y p h (!h) ++ b))
        (crossings e) := by
      intro v hv
      apply bound v
      rcases List.mem_append.mp hv with k | k
      · exact List.mem_append_right _ k
      · exact List.mem_append_left _ k
    have rest' : Orbit (decode d) ([] ++ b) := rest
    have len' : (([] : Word) ++ b).length = 2*crossings d := len
    cases r
    · have q : mates x y p h (!h) false = pair x y (!p) h (!h) := rfl
      have q' : pair x y p h (!h) = mates x y (!p) h (!h) false := by
        cases p <;> rfl
      have eq : mates x y p h (!h) false ++ (pair x y p h (!h) ++ b) =
          pair x y (!p) h (!h) ++ [] ++ mates x y (!p) h (!h) false ++ b := by
        rw [q,← q',List.append_nil,List.append_assoc]
      rw [eq] at turn' cap
      exact lens_core diff rfl (Or.inr rfl) rfl cb turn' cap rest' size len'
    · have q : mates x y p h (!h) true = pair y x (!p) (!h) h := rfl
      have q' : pair x y p h (!h) = mates y x (!p) (!h) h true := by
        cases p <;> rfl
      have eq : mates x y p h (!h) true ++ (pair x y p h (!h) ++ b) =
          pair y x (!p) (!h) h ++ [] ++ mates y x (!p) (!h) h true ++ b := by
        rw [q,← q',List.append_nil,List.append_assoc]
      rw [eq] at turn' cap
      exact lens_core (Ne.symm diff) (by cases h <;> rfl) (Or.inr rfl) rfl
        (clear_swap cb) turn' cap rest' size len'
  · exact lens_core diff rfl (Or.inl z) cb cc same bound rest size len

#print axioms loop_down
#print axioms lens_down
end KT84.Actual
