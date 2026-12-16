import FaceLabels
import TwoExamined

namespace KT84.ShadowEdges
open H7.Raw H7.Raw.Local KT84.Surface KT84.Kernel KT84.StartDown KT84.UndoSwap
open KT84.TriangleCarry (readVisit decoded)
open KT84.FaceLabels (label pair edge_pair)
def names (e : Arc) := (e.1.name,e.2.name)
def arc (d : Diagram) (p : Nat) : Arc :=
  let a := edgeAt d.visits.length p
  (readVisit d a, readVisit d (after d a))

theorem locate {w : Word} {i : Nat} {v : Visit} (h : w[i]? = some v) :
    ∃ l r : Word, w = l ++ v :: r ∧ l.length=i := by
  induction w generalizing i with
  | nil => simp at h
  | cons a w ih =>
    cases i with
    | zero =>
      have eq : a=v := Option.some.inj h
      exact ⟨[],w,by rw [eq]; rfl,rfl⟩
    | succ i =>
      obtain ⟨l,r,e,n⟩ := ih (i:=i) h
      exact ⟨a::l,r,by rw [e]; rfl,by simp [n]⟩

theorem read_suffix (l r : Word) (i : Nat) : (l++r)[l.length+i]? = r[i]? := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simpa only [List.cons_append,List.length_cons,Nat.succ_add,List.getElem?_cons_succ] using ih

theorem adjacent_ring {w : Word} {i : Nat} {u v : Visit}
    (first : w[i]?=some u) (second : w[(i+1)%w.length]? = some v) : (u,v) ∈ ring w := by
  obtain ⟨l,r,eq,len⟩ := locate first
  subst w
  cases r with
  | nil =>
    have stop : (l++[u]).length=i+1 := by simp [len]
    rw [stop,Nat.mod_self] at second
    apply (KT84.StartDown.cut_mem l [u] _).mpr
    cases l with
    | nil =>
      have idv : u=v := Option.some.inj second
      simp [← idv,ring,trail]
    | cons b l =>
      have idv : b=v := Option.some.inj second
      simp [← idv,ring,trail]
  | cons b r =>
    have small : i+1 < (l++u::b::r).length := by simp [len]
    rw [Nat.mod_eq_of_lt small,← len,read_suffix] at second
    have idv : b=v := Option.some.inj second
    exact idv ▸ pair_mem l r u b

theorem actual_arc {d : Diagram} {p : Nat} (cap : p < 2*d.visits.length) :
    arc d p ∈ ring (decode d) := by
  let a := edgeAt d.visits.length p
  have h : a<d.visits.length := edge_bound cap
  have nxt : after d a < d.visits.length := Nat.mod_lt _ (by omega)
  apply adjacent_ring (decoded h)
  simpa only [decode,List.length_map,after] using decoded nxt

theorem actual_edges {d : Diagram} (vd : Valid d) {p q r : Nat} (ok : triangle d p q r = true) :
    let x := arc d p
    let y := arc d q
    let z := arc d r
    x ∈ ring (decode d) ∧ y ∈ ring (decode d) ∧ z ∈ ring (decode d) ∧
    ∃ A B C : Nat, [A,B,C].Nodup ∧ pair (names x) A B ∧ pair (names y) B C ∧ pair (names z) C A := by
  obtain ⟨a,b,c,dist,x,y,z⟩ := KT84.FaceLabels.triangle_edges vd ok
  simp only [triangle,Bool.and_eq_true,decide_eq_true_eq] at ok
  have cycle := ok.1.1.1
  exact ⟨actual_arc (port_bound cycle.1),actual_arc (port_bound cycle.2.1),
    actual_arc (port_bound cycle.2.2),a,b,c,dist,x,y,z⟩

#print axioms adjacent_ring
#print axioms actual_arc
#print axioms actual_edges
end KT84.ShadowEdges
