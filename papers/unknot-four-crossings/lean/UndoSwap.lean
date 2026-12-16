import Segment

namespace KT84.UndoSwap
open H7.Raw KT84.Kernel KT84.Surface
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000

def six (d : Diagram) (a b c : Nat) := [a,after d a,b,after d b,c,after d c]
def σ (d : Diagram) (a b c i : Nat) := exch d a (exch d b (exch d c i))

theorem swap_twice (d : Diagram) (a b c i : Nat) (free : (six d a b c).Nodup) :
    σ d a b c (σ d a b c i) = i := by
  have vals : i = a ∨ i = after d a ∨ i = b ∨ i = after d b ∨
      i = c ∨ i = after d c ∨ i ∉ six d a b c := by simp [six]; grind
  simp [six] at free
  rcases vals with e|e|e|e|e|e|e
  all_goals simp [σ,exch,six] at *
  all_goals grind (splits := 24)

theorem switch_bounded {d : Diagram} {a i : Nat} (ha : a < d.visits.length) (hi : i < d.visits.length) :
    exch d a i < d.visits.length := by
  have nxt : after d a < d.visits.length := Nat.mod_lt _ (by omega)
  simp only [exch]
  split <;> first | assumption | split <;> assumption

theorem read_flip (d : Diagram) (a b c i : Nat) (hi : i < d.visits.length) :
    get (flip3 d a b c) i = get d (σ d a b c i) := by
  simp [KT84.Kernel.get,flip3,σ,hi]

theorem preserved_perm (d : Diagram) (a b c i : Nat) :
    σ (flip3 d a b c) a b c i = σ d a b c i := by
  have after' (j : Nat) : after (flip3 d a b c) j = after d j := by simp [after,flip3]
  have single (j k : Nat) : exch (flip3 d a b c) j k = exch d j k := by
    by_cases h : k = j
    · simp [exch,after',h]
    · by_cases t : k = after d j <;> simp [exch,after',h,t]
  simp only [σ,single]

theorem restore (d : Diagram) (a b c : Nat) (ha : a < d.visits.length)
    (hb : b < d.visits.length) (hc : c < d.visits.length) (free : (six d a b c).Nodup) :
    flip3 (flip3 d a b c) a b c = d := by
  let e := flip3 d a b c
  have len : e.visits.length = d.visits.length := by simp [e,flip3]
  have lists : (flip3 e a b c).visits = d.visits := by
    apply List.ext_getElem
    · simp [flip3,len]
    · intro i hi hj
      have idx : σ d a b c i < d.visits.length :=
        switch_bounded ha (switch_bounded hb (switch_bounded hc hj))
      have twice : get (flip3 e a b c) i = get d i := by
        rw [read_flip e a b c i (len.symm ▸ hj),preserved_perm d a b c i,
          read_flip d a b c _ idx,swap_twice d a b c i free]
      simpa only [KT84.Kernel.get,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,
        Option.getD_some] using twice
  exact congrArg (fun vs => Diagram.mk vs d.hands) lists

theorem port_bound {d : Diagram} {p q : Nat}
    (h : KamuiKnot.Sphere.faceNext (diagram d) p = some q) : p < 2*d.visits.length := by
  by_cases cap : p < 2*d.visits.length
  · exact cap
  · have large := Nat.le_of_not_gt cap
    have big : p ≥ 2*(diagram d).visits.length := by simpa [diagram] using large
    simp [KamuiKnot.Sphere.faceNext,big] at h

theorem edge_bound {n p : Nat} (h : p < 2*n) : edgeAt n p < n := by
  unfold edgeAt
  split
  · omega
  · exact Nat.mod_lt _ (by omega)

theorem triangle_restore {d : Diagram} {p q r : Nat} (ok : triangle d p q r = true) :
    flip3 (output d p q r) (edgeAt d.visits.length p) (edgeAt d.visits.length q)
      (edgeAt d.visits.length r) = d := by
  simp only [triangle,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨turns,_⟩,free⟩,_⟩ := ok
  exact restore d _ _ _ (edge_bound (port_bound turns.1)) (edge_bound (port_bound turns.2.1))
    (edge_bound (port_bound turns.2.2)) free

#print axioms swap_twice
#print axioms restore
#print axioms triangle_restore
end KT84.UndoSwap
