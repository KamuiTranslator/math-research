import TwoExamined

namespace KT84.LiftKink
open H7.Raw H7.Raw.Local KT84.Surface KT84.Guarded KT84.Equivalence
open KT84.Normal (single_cut cut_mem Cut)

/-- Lift the marked pair through the actual lower output's word
    equivalence. The support injection need not extend to a permutation
    of all natural numbers. The new label is handled separately. -/
theorem one {lo hi : Cell} {w : Word} {m : Nat} (p h : Bool)
    (small : View lo.val w) (big : View hi.val (loopPair m p h ++ w))
    (fresh : ∀ v ∈ w, v.name ≠ m) : relation.birth lo.val hi.val := by
  obtain ⟨_,⟨a,b,src,rfl⟩,f,g,dst,back⟩ := single_cut small.1
  let n := crossings lo.val
  let t := b++a
  let L := loopPair (n+1) p h
  have qt : Orbit (decode lo.val) t := src ▸ Orbit.cut a b
  have width : t.length = 2*n := (orbit_length qt).symm.trans ((orbit_length small.1).trans small.2)
  have bound : Bounded t n := by
    intro v hv
    have old := (cut_mem (show Cut (a++b) t from ⟨a,b,rfl,rfl⟩) v).mpr hv
    rw [← src] at old
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp old
    exact (KT84.Inventory.labels lo.property x hx).2
  let F (k : Nat) := if k=n+1 then m else f k
  have pre {v} (hv : v ∈ t) : v.name ≠ n+1 := by have := bound v hv; omega
  have post {v} (hv : v ∈ t) : f v.name ≠ m := by
    have target : renamed f v ∈ w := dst ▸ List.mem_map.mpr ⟨v,hv,rfl⟩
    exact fresh _ target
  have inv {v} (hv : v ∈ L) : v.name=n+1 := by
    simp [L,loopPair] at hv
    rcases hv with rfl|rfl <;> rfl
  have inject (x : Visit) (hx : x ∈ L++t) (y : Visit) (hy : y ∈ L++t)
      (eq : F x.name = F y.name) : x.name=y.name := by
    rcases List.mem_append.mp hx with lx|lx <;> rcases List.mem_append.mp hy with ly|ly
    · exact (inv lx).trans (inv ly).symm
    · simp [F,inv lx,pre ly] at eq
      exact (post ly eq.symm).elim
    · simp [F,pre lx,inv ly] at eq
      exact (post lx eq).elim
    · simp [F,pre lx,pre ly] at eq
      exact (back x lx).symm.trans ((congrArg g eq).trans (back y ly))
  have moved : t.map (renamed F) = t.map (renamed f) := by
    apply List.map_congr_left
    intro z hz
    simp [renamed,F,pre hz]
  have word : (L++t).map (renamed F) = loopPair m p h ++ w := by
    rw [List.map_append,moved,dst]
    simp [L,loopPair,F,renamed,t]
  have link : Orbit (L++t) (loopPair m p h ++ w) := word ▸ Orbit.relabel (L++t) F inject
  have bv : View hi.val (L++t) :=
    ⟨big.1.chain link.sym,(orbit_length link).trans big.2⟩
  exact ⟨lo.property,hi.property,Up.one (w:=t) (i:=0) (p:=p) (h:=h)
    ⟨⟨qt,width⟩,bound⟩ (.inl rfl) (by simpa [L,n,addI] using bv)⟩

#print axioms one
end KT84.LiftKink
