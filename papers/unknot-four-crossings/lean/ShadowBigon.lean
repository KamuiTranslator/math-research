import ShadowEdges
import LensAtMark

namespace KT84.ShadowBigon
open H7.Raw H7.Raw.Local KT84.Kernel KT84.Surface KT84.StartDown KT84.ShadowEdges
open KT84.FaceLabels (pair)
open KT84.LensAtMark (hi old arcs touches)

def sides (w : Word) (a b : Visit) := trail b (w++[a])

def Shadow (a b : Visit) (w : Word) := a.name ≠ b.name ∧
  ∃ j ∈ sides w a b, pair (names j) a.name b.name

theorem only_arms {e : Arc} {u v a b : Visit} {m : Nat} {w : Word}
    (um : u.name=m) (vm : v.name=m) (fresh : ∀ z ∈ old a b w, z.name ≠ m)
    (atE : e ∈ ring (hi u v a b w)) (active : touches m e) (notloop : e.1.name ≠ e.2.name) :
    e=(a,u) ∨ e=(v,b) := by
  rw [arcs] at atE
  simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at atE
  rcases atE with rfl|rfl|interior|rfl
  · exact (notloop (um.trans vm.symm)).elim
  · exact .inr rfl
  · obtain ⟨l,r⟩ := trail_vertices (u:=e.1) (v:=e.2) interior
    exact (active.elim (fresh _ l) (fresh _ r)).elim
  · exact .inl rfl

theorem if_corner {x y z : Arc} {u v a b : Visit} {m B C : Nat} {w : Word}
    (um : u.name=m) (vm : v.name=m) (fresh : ∀ t ∈ old a b w, t.name ≠ m)
    (hx : x ∈ ring (hi u v a b w)) (hy : y ∈ ring (hi u v a b w)) (hz : z ∈ ring (hi u v a b w))
    (mB : m≠B) (mC : m≠C) (BC : B≠C)
    (px : pair (names x) m B) (py : pair (names y) B C) (pz : pair (names z) C m) :
    Shadow a b w := by
  have ex := only_arms um vm fresh hx (by unfold touches; rcases px with h|h <;> grind [names])
    (by rcases px with h|h <;> grind [names])
  have ez := only_arms um vm fresh hz (by unfold touches; rcases pz with h|h <;> grind [names])
    (by rcases pz with h|h <;> grind [names])
  have na : a.name ≠ m := fresh _ (by simp [old])
  have nb : b.name ≠ m := fresh _ (by simp [old])
  have inside : y ∈ sides w a b := by
    rw [arcs] at hy
    simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|h|rfl
    · rcases py with h|h <;> grind [names]
    · rcases py with h|h <;> grind [names]
    · exact h
    · rcases py with h|h <;> grind [names]
  have ends : (a.name=B ∧ b.name=C) ∨ (a.name=C ∧ b.name=B) := by
    rcases ex with rfl|rfl <;> rcases ez with rfl|rfl <;> unfold KT84.FaceLabels.pair names at px pz <;> grind
  unfold Shadow
  refine ⟨by grind,y,inside,?_⟩
  rcases ends with ⟨s,t⟩|⟨s,t⟩ <;> rw [s,t] <;> unfold KT84.FaceLabels.pair at py ⊢ <;> grind

/-- A triangle on the fixed representative either stays on the old
    linear subarc or the old gap is accompanied by another traversal
    edge joining the same distinct names. Neither height nor writhe
    of these two shadow edges is restricted. -/
theorem dichotomy {d : Diagram} (vd : Valid d) {p q r : Nat} (ok : triangle d p q r = true)
    {u v a b : Visit} {m : Nat} {w : Word} (word : decode d = hi u v a b w)
    (um : u.name=m) (vm : v.name=m) (fresh : ∀ t ∈ old a b w, t.name ≠ m) :
    (arc d p ∈ sides w a b ∧ arc d q ∈ sides w a b ∧ arc d r ∈ sides w a b) ∨ Shadow a b w := by
  obtain ⟨xp,yp,zp,A,B,C,dist,x,y,z⟩ := actual_edges vd ok
  rw [word] at xp yp zp
  simp at dist
  by_cases aM : A=m
  · subst A
    exact .inr (if_corner um vm fresh xp yp zp (by grind) (by grind) (by grind) x y z)
  by_cases bM : B=m
  · subst B
    exact .inr (if_corner um vm fresh yp zp xp (by grind) (by grind) (by grind) y z x)
  by_cases cM : C=m
  · subst C
    exact .inr (if_corner um vm fresh zp xp yp (by grind) (by grind) (by grind) z x y)
  have inner {i : Arc} {U V : Nat} (e : i ∈ ring (hi u v a b w)) (rel : pair (names i) U V)
      (nu : U≠m) (nv : V≠m) : i ∈ sides w a b := by
    rw [arcs] at e
    simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl|e|rfl
    · rcases rel with h|h <;> grind [names]
    · rcases rel with h|h <;> grind [names]
    · exact e
    · rcases rel with h|h <;> grind [names]
  exact .inl ⟨inner xp x aM bM,inner yp y bM cM,inner zp z cM aM⟩

#print axioms only_arms
#print axioms if_corner
#print axioms dichotomy
end KT84.ShadowBigon
