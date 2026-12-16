import StoredFold
import ShadowBigon

namespace KT84.MarkedSide
open H7.Raw H7.Raw.Local KT84.Surface KT84.Kernel KT84.Guarded KT84.Offsets
open KT84.Peel (mark tag sign)
open KT84.ProjectIII (Interior)
open KT84.ShadowEdges (arc names actual_edges)
open KT84.LensAtMark (old hi touches)
open KT84.ShadowBigon (Shadow if_corner)

theorem outer_edge {n p : Nat} (cap : p<2*(n+2)) (outside : ¬(0<p ∧ p+1<2*n)) :
    n ≤ edgeAt (n+2) p ∨ n ≤ (edgeAt (n+2) p + 1)%(n+2) := by
  let e := edgeAt (n+2) p
  by_cases large : n ≤ e
  · exact .inl large
  · have gap : p=0 ∨ 2*n ≤ p+1 := by omega
    have close : n ≤ e+1 := by
      dsimp only [e]
      rw [KT84.Ports.edge_formula cap]
      unfold KT84.Ports.edgeIndex
      repeat' split
      all_goals omega
    have small : e+1 < n+2 := by omega
    exact .inr ((Nat.mod_eq_of_lt small).symm ▸ close)

theorem fresh_visit {d : Diagram} (s h : Bool) {i : Nat}
    (oldEnd : d.visits.length ≤ i) (end' : i < (mark d s h).visits.length) :
    (KT84.TriangleCarry.readVisit (mark d s h) i).name = crossings d+1 := by
  have len : (mark d s h).visits.length = d.visits.length+2 := by simp [mark]
  have say (j : Nat) : (mark d s h).visits[d.visits.length+j]? =
      [tag (crossings d) s,tag (crossings d) (!s)][j]? :=
    KT84.RemoteIII.read_suffix _ _ _
  change ((mark d s h).visits[i]?.getD 0).natAbs = _
  have possible : i = d.visits.length+0 ∨ i=d.visits.length+1 := by omega
  rcases possible with hx|hx <;> rw [hx,say] <;> simp [KT84.Peel.tag_abs]

theorem outer_touches {d : Diagram} (s h : Bool) {p : Nat}
    (cap : p < 2*(mark d s h).visits.length) (outside : ¬Interior d p) :
    touches (crossings d+1) (arc (mark d s h) p) := by
  let g := mark d s h
  have len : g.visits.length=d.visits.length+2 := by simp [g,mark]
  have cap' : p < 2*g.visits.length := cap
  have ex := outer_edge (len ▸ cap') outside
  let i := edgeAt g.visits.length p
  have ib : i < g.visits.length := KT84.UndoSwap.edge_bound cap'
  have ab : after g i < g.visits.length := Nat.mod_lt _ (by omega)
  have where' : d.visits.length ≤ i ∨ d.visits.length ≤ after g i := by
    simpa only [i,after,len] using ex
  exact where'.elim (fun a => Or.inl (fresh_visit s h a ib)) (fun a => Or.inr (fresh_visit s h a ab))

theorem alternative {d : Cell} (s h : Bool) {p q r : Nat} {a b : Visit} {w : Word}
    (parent : decode d.val = old a b w) (v : Valid (mark d.val s h))
    (ok : triangle (mark d.val s h) p q r = true) :
    (Interior d.val p ∧ Interior d.val q ∧ Interior d.val r) ∨ Shadow a b w := by
  let g := mark d.val s h
  let m := crossings d.val+1
  let u : Visit := ⟨m,s,h⟩
  let t : Visit := ⟨m,!s,h⟩
  have lab := KT84.Inventory.labels d.property
  have fresh : ∀ z ∈ old a b w, z.name ≠ m := by
    intro z hz
    rw [← parent] at hz
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hz
    have bound := (lab k hk).2
    change k.natAbs ≠ crossings d.val+1
    omega
  have ring {A : KT84.StartDown.Arc} (mem : A ∈ KT84.StartDown.ring (decode g)) :
      A ∈ KT84.StartDown.ring (hi u t a b w) := by
    change A ∈ KT84.StartDown.ring (decode (mark d.val s h)) at mem
    rw [KT84.Peel.decode_mark d.val s h lab,parent] at mem
    exact (KT84.StartDown.cut_mem _ _ A).mp mem
  obtain ⟨hx,hy,hz,A,B,C,dist,x,y,z⟩ := actual_edges v ok
  have XP := ring hx
  have YP := ring hy
  have ZP := ring hz
  simp at dist
  by_cases ax : A=m
  · subst A; exact .inr (if_corner (u:=u) (v:=t) (m:=m) rfl rfl fresh XP YP ZP (by grind) (by grind) (by grind) x y z)
  by_cases bx : B=m
  · subst B; exact .inr (if_corner (u:=u) (v:=t) (m:=m) rfl rfl fresh YP ZP XP (by grind) (by grind) (by grind) y z x)
  by_cases cx : C=m
  · subst C; exact .inr (if_corner (u:=u) (v:=t) (m:=m) rfl rfl fresh ZP XP YP (by grind) (by grind) (by grind) z x y)
  have inside {P U V : Nat} (cap : P<2*g.visits.length)
      (pair : KT84.FaceLabels.pair (names (arc g P)) U V) (left : U≠m) (right : V≠m) : Interior d.val P := by
    by_cases yes : Interior d.val P
    · exact yes
    · exfalso
      have touched : touches m (arc g P) := outer_touches s h cap yes
      unfold touches at touched
      rcases pair with way|way <;> grind [names]
  simp only [triangle,Bool.and_eq_true,decide_eq_true_eq] at ok
  have cyc := ok.1.1.1
  exact .inl ⟨inside (KT84.UndoSwap.port_bound cyc.1) x ax bx,inside (KT84.UndoSwap.port_bound cyc.2.1) y bx cx,
    inside (KT84.UndoSwap.port_bound cyc.2.2) z cx ax⟩

theorem fold_or_shadow {rows : List Cell} {row d dest : Cell} (s h : Bool)
    {p q r : Nat} {a b : Visit} {w : Word} (parent : decode d.val = old a b w)
    (vh : Valid (mark d.val s h)) (rank : crossings d.val=86) (base : Same d.val row.val)
    (stored : KT84.StoredFold.StoredSide rows row.val)
    (ok : triangle (mark d.val s h) p q r = true)
    (landing : Same (output (mark d.val s h) p q r) dest.val) :
    (crossings dest.val = 87 ∧ ∃ z, relation.lower dest.val z ∧ kept rows z) ∨ Shadow a b w := by
  rcases alternative s h parent vh ok with ⟨i,j,k⟩|extra
  · exact .inl (KT84.StoredFold.fold s h base stored rank i j k ok landing)
  · exact .inr extra

#print axioms outer_touches
#print axioms alternative
#print axioms fold_or_shadow
end KT84.MarkedSide
