import Deficit21
/- KT84-FULL 01-22. One direction suffices: follow deterministic arrows
   from a dart already in a face. No global inverse and no assumptions
   about the number of faces of the larger diagram. -/
namespace KT84.Insertion22
open KamuiKnot.Sphere KT84.Reject16 KT84.Ports19 KT84.Deficit21
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

structure Wires (f : Nat → Option Nat) (s : FaceTable) (g : Diagram)
    (T L B : Nat → Nat) (p h r same : Bool) : Prop where
  input : ∀ i < ports same, L i = T (B i)
  ordinary : ∀ x ∈ s.flatten, (∀ i < ports same, x ≠ B i) →
    ∀ y, f x = some y → faceNext g (T x) = some (T y)
  old : ∀ j < ports same, B j ∈ s.flatten
  wire : ∀ i < 12, (i < ports same ∨ 4 ≤ i) →
    let j := next p h r same i
    faceNext g (L i) =
      if j < 4 then (f (B j)).map T else some (L j)
  covers : ∀ x < 4*g.cw.length,
    (∃ a ∈ s.flatten, T a = x) ∨ (∃ j < 8, L (4+j) = x)

theorem eject {f s g T L B p h r same} (d : Wires f s g T L B p h r same)
    {w : List Nat} (cl : Closed (faceNext g) w) {t : List Nat}
    (n i : Nat) (hi : i < 12) (act : i < ports same ∨ 4 ≤ i) (mem : L i ∈ w)
    (endok : KT84.Ports19.follow (next p h r same) t n i < 12) :
    let j := KT84.Ports19.follow (next p h r same) t n i
    if j < 4 then ∃ y, f (B j) = some y ∧ T y ∈ w else L j ∈ w := by
  induction n generalizing i with
  | zero => simp [KT84.Ports19.follow] at endok
  | succ n ih =>
    let j := next p h r same i
    obtain ⟨y,hy,step⟩ := cl _ mem
    rw [d.wire i hi act] at step
    change (if j < 4 then (f (B j)).map T else some (L j)) = some y at step
    have pass := boundary p h r same
    simp only [contract,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at pass
    have hj : j < 12 := pass.2 i hi
    by_cases ex : j < 4
    · have done : j < 4 ∨ j ∈ t := Or.inl ex
      rw [ite_eq_left ex] at step
      obtain ⟨q,hq,eq⟩ := Option.map_eq_some_iff.mp step
      change KT84.Ports19.follow _ _ _ _ < _ at endok
      simp only [KT84.Ports19.follow,show next p h r same i = j from rfl,ite_eq_left done,ite_eq_left ex]
      exact ⟨q,hq,eq.symm ▸ hy⟩
    · rw [ite_eq_right ex] at step
      have hm : L j ∈ w := (Option.some.inj step).symm ▸ hy
      by_cases stop : j ∈ t
      · have done : j < 4 ∨ j ∈ t := Or.inr stop
        simp only [KT84.Ports19.follow,show next p h r same i = j from rfl,ite_eq_left done,ite_eq_right ex]
        exact hm
      · have more : ¬ (j < 4 ∨ j ∈ t) := fun q => q.elim ex stop
        simp only [KT84.Ports19.follow,show next p h r same i = j from rfl,ite_eq_right more] at endok ⊢
        exact ih j hj (.inr (by omega)) hm endok

theorem cut {f s g T L B p h r same} (d : Wires f s g T L B p h r same)
    (cy : FaceCycles f s) (no : ¬ (same && r) = true)
    (split : ∀ w ∈ s, B (u p h r same) ∈ w → B (v p h r same) ∉ w) :
    Cut f s g T (B (u p h r same)) (B (v p h r same)) (L (lensA p h r)) := by
  have pass := boundary p h r same
  simp only [contract,Bool.and_eq_true,List.all_eq_true,List.mem_range,beq_iff_eq,decide_eq_true_eq] at pass
  have n : ports same ≤ 4 := by cases same <;> decide
  refine ⟨cy,split,?_,?_⟩
  · intro w cl x hx ha hb y link inside
    by_cases e : ∃ i < ports same, x = B i
    · obtain ⟨i,hi,rfl⟩ := e
      have iu : i ≠ u p h r same := fun e => ha (congrArg B e)
      have iv : i ≠ v p h r same := fun e => hb (congrArg B e)
      have path := pass.1.1.2 i hi
      simp only [exch,ite_eq_right iu,ite_eq_right iv] at path
      have done := eject d cl (t:=[]) 10 i (by omega) (.inl hi) (by rwa [d.input i hi]) (by rw [path]; omega)
      rw [path,ite_eq_left (by omega : i < 4)] at done
      obtain ⟨z,hz,good⟩ := done
      exact (Option.some.inj (hz.symm.trans link)) ▸ good
    · exact go cl inside (d.ordinary x hx (fun i hi h => e ⟨i,hi,h⟩) y link)
  · intro w cl x hx cap
    rcases d.covers x cap with ⟨a,ha,rfl⟩|⟨i,hi,rfl⟩
    · exact .inr ⟨_,ha,hx⟩
    have path := pass.1.2 i hi
    have one : stops p h r same = [lensA p h r] := by simp [stops,no]
    rw [one] at path
    simp only [List.mem_singleton] at path
    have lim : 4 ≤ lensA p h r ∧ lensA p h r < 12 := by unfold lensA;split <;> omega
    have done := eject d cl (t:=[lensA p h r]) 10 (4+i) (by omega) (.inr (by omega)) hx (by omega)
    rcases path with low | high
    · rw [ite_eq_left (Nat.lt_of_lt_of_le low n)] at done
      obtain ⟨y,hy,good⟩ := done
      obtain ⟨l,hl,hh⟩ := List.mem_flatten.mp (d.old _ low)
      obtain ⟨a,ls,rfl,cc⟩ := project cy l hl
      exact .inr ⟨y,List.mem_flatten.mpr ⟨_,hl,go (KT84.Reject16.follow cc) hh hy⟩,good⟩
    · rw [high,ite_eq_right (Nat.not_lt.mpr lim.1)] at done
      exact .inl done

#print axioms eject
#print axioms cut
end KT84.Insertion22
