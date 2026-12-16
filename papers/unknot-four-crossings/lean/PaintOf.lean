import KT84Step

/- Paint from its two steps. A point of one edge is joined to any other
   point of that edge by EdgeStep, and to the next edge by TurnStep. -/
namespace KT84.Turn
open KT84.Actual
set_option maxHeartbeats 4000000

/-! ## Points with the same place, arcs with the same walls -/

open Classical in
theorem place_same {P : Knot} {i a b j a' b' : Nat}
    (h : ∀ s, Ahead P i a b s ↔ Ahead P j a' b' s) : place P i a b = place P j a' b' := by
  unfold place
  apply List.countP_congr
  intro s _
  constructor
  · intro k
    exact @decide_eq_true _ (Classical.propDecidable _)
      ((h s).mp (@of_decide_eq_true _ (Classical.propDecidable _) k))
  · intro k
    exact @decide_eq_true _ (Classical.propDecidable _)
      ((h s).mpr (@of_decide_eq_true _ (Classical.propDecidable _) k))

/-- The open arc from o to x crosses edge j at a strand with a wall. -/
def Cut (P : Knot) (m : Coat) (o x : V3) (j : Nat) : Prop :=
  ∃ s t c e : Nat, 0 < s ∧ 0 < t ∧ 0 < c ∧ 0 < e ∧ mix s t o x = spot P j c e ∧
    wall m (place P j c e) = true

open Classical in
noncomputable def cutB (P : Knot) (m : Coat) (o x : V3) (j : Nat) : Bool :=
  decide (Cut P m o x j)

theorem cutB_iff (P : Knot) (m : Coat) (o x : V3) (j : Nat) :
    cutB P m o x j = true ↔ Cut P m o x j := by
  unfold cutB
  exact ⟨fun h => @of_decide_eq_true _ (Classical.propDecidable _) h,
    fun h => @decide_eq_true _ (Classical.propDecidable _) h⟩

open Classical in
theorem walls_cut (P : Knot) (m : Coat) (o x : V3) :
    walls P m o x = (List.range P.length).countP (cutB P m o x) := by
  unfold walls
  apply List.countP_congr
  intro j _
  constructor
  · intro k
    exact (cutB_iff P m o x j).mpr (@of_decide_eq_true _ (Classical.propDecidable _) k)
  · intro k
    exact @decide_eq_true _ (Classical.propDecidable _) ((cutB_iff P m o x j).mp k)

theorem bool_of {p q : Bool} (h : p = true ↔ q = true) : p = q := by
  cases p <;> cases q
  · rfl
  · exact h.mpr rfl
  · exact (h.mp rfl).symm
  · rfl

/-! ## Equal ratios -/

theorem ratio_lt {a b a' b' e f : Nat} (pa : 0 < a) (pa' : 0 < a') (h : b*a' = b'*a)
    (k : f*a < b*e) : f*a' < b'*e := by
  have l : a*(f*a') < a*(b'*e) := by
    calc a*(f*a') = a'*(f*a) := by ac_rfl
      _ < a'*(b*e) := Nat.mul_lt_mul_of_pos_left k pa'
      _ = (b*a')*e := by ac_rfl
      _ = (b'*a)*e := by rw [h]
      _ = a*(b'*e) := by ac_rfl
  exact Nat.lt_of_mul_lt_mul_left l

theorem place_ratio {P : Knot} {i a b a' b' : Nat} (pa : 0 < a) (pa' : 0 < a')
    (h : b*a' = b'*a) : place P i a b = place P i a' b' := by
  apply place_same
  intro s
  constructor
  · rintro ⟨cr,k | ⟨k,e,f,g,z,pos,hit,lt⟩⟩
    · exact ⟨cr,Or.inl k⟩
    · exact ⟨cr,Or.inr ⟨k,e,f,g,z,pos,hit,ratio_lt pa pa' h lt⟩⟩
  · rintro ⟨cr,k | ⟨k,e,f,g,z,pos,hit,lt⟩⟩
    · exact ⟨cr,Or.inl k⟩
    · exact ⟨cr,Or.inr ⟨k,e,f,g,z,pos,hit,ratio_lt pa' pa h.symm lt⟩⟩

theorem mix_ratio {a b a' b' : Nat} (s t : Nat) (h : b*a' = b'*a) (o u w : V3) :
    mix (a'*s) (t*a) o (mix a' b' u w) = smul (a' : Int) (mix s t o (mix a b u w)) := by
  have k : (b : Int)*(a' : Int) = (b' : Int)*(a : Int) := by
    rw [← Int.natCast_mul,← Int.natCast_mul,h]
  simp only [mix,plus,smul,Int.natCast_mul,V3.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> grind

theorem mix_times (n c e : Nat) (u w : V3) :
    smul (n : Int) (mix c e u w) = mix (n*c) (n*e) u w := by
  simp only [mix,plus,smul,Int.natCast_mul,V3.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> grind

theorem cut_ratio {P : Knot} {m : Coat} {o : V3} {i a b a' b' j : Nat} (pa : 0 < a)
    (pa' : 0 < a') (h : b*a' = b'*a) (k : Cut P m o (spot P i a b) j) :
    Cut P m o (spot P i a' b') j := by
  obtain ⟨s,t,c,e,ps,pt,pc,pe,hit,w⟩ := k
  refine ⟨a'*s,t*a,a'*c,a'*e,Nat.mul_pos pa' ps,Nat.mul_pos pt pa,Nat.mul_pos pa' pc,
    Nat.mul_pos pa' pe,?_,?_⟩
  · have e1 : mix (a'*s) (t*a) o (spot P i a' b') =
        smul (a' : Int) (mix s t o (spot P i a b)) := mix_ratio s t h o _ _
    rw [e1,hit]
    exact mix_times a' c e _ _
  · rw [← place_ratio (P := P) (i := j) pc (Nat.mul_pos pa' pc)
      (show e*(a'*c) = (a'*e)*c by ac_rfl)]
    exact w

theorem gauge_ratio {P : Knot} (m : Coat) (o : V3) {i a b a' b' : Nat} (s : Bool)
    (pa : 0 < a) (pa' : 0 < a') (h : b*a' = b'*a) :
    gauge P m o i a b s = gauge P m o i a' b' s := by
  have e : walls P m o (spot P i a b) = walls P m o (spot P i a' b') := by
    rw [walls_cut,walls_cut]
    apply List.countP_congr
    intro j _
    rw [cutB_iff,cutB_iff]
    exact ⟨cut_ratio pa pa' h,cut_ratio pa' pa h.symm⟩
  unfold gauge found
  rw [e,place_ratio pa pa' h]

/-! ## Paint -/

theorem paint_of (edge : EdgeStep) (turn : TurnStep) : Paint := by
  intro P d m o gp rd ev ap
  have len := gp.enough
  have along : ∀ i a b a' b' s, Plain P i a b → Fair P o (spot P i a b) →
      Plain P i a' b' → Fair P o (spot P i a' b') →
      gauge P m o i a b s = gauge P m o i a' b' s := by
    intro i a b a' b' s p f p' f'
    rcases Nat.lt_trichotomy (b*a') (b'*a) with h | h | h
    · exact edge P d m o gp rd ev ap i a b a' b' s p f p' f' h
    · exact gauge_ratio m o s p.2.1 p'.2.1 h
    · exact (edge P d m o gp rd ev ap i a' b' a b s p' f' p f h).symm
  obtain ⟨a0,b0,_,_,p0,f0,_⟩ := turn P d m o gp rd ev ap 0 (by omega)
  have all : ∀ i, i < P.length → ∀ a b, Plain P i a b → Fair P o (spot P i a b) →
      gauge P m o i a b true = gauge P m o 0 a0 b0 true := by
    intro i
    induction i with
    | zero =>
      intro _ a b p f
      exact along 0 a b a0 b0 true p f p0 f0
    | succ i ih =>
      intro hi a b p f
      obtain ⟨a1,b1,a2,b2,p1,f1,p2,f2,e⟩ := turn P d m o gp rd ev ap i hi
      exact (along (i+1) a b a2 b2 true p f p2 f2).trans
        ((e true).symm.trans (ih (by omega) a1 b1 p1 f1))
  refine ⟨gauge P m o 0 a0 b0 true,?_⟩
  intro i a b s p f
  have k := all i p.1 a b p f
  show gauge P m o i a b s = gauge P m o 0 a0 b0 true
  cases s
  · exact (two_sides P m o i a b).symm.trans k
  · exact k

#print axioms gauge_ratio
#print axioms paint_of
end KT84.Turn
