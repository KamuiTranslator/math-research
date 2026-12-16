import Register25
/- KT84 01-26. Connect the actual crossing-rotation calls to the
   finite port computation, without assuming a face count formula. -/
namespace KT84.Wiring26
open KamuiKnot.Sphere KamuiKnot.Sphere.LabelRotation KT84.Ports KT84.Ports19
open KT84.Map23 KT84.Register25 KT84.Insertion22 KT84.Reject16
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

theorem port_lt {g n i : Nat} (gn : g<n) (hi : i < ports (decide (g=0))) :
    B n g i < 2*n := by
  have small : i<4 := by unfold ports at hi; split at hi <;> omega
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases h with rfl|rfl|rfl|rfl <;> simp [B] <;> omega

theorem adj_lt {n i : Nat} (hi : i<2*n) : adjacent (2*n) i < 2*n := by
  unfold adjacent
  split <;> split <;> omega

theorem link {d e : Diagram} {s t : FaceTable} {g n : Nat} {p h r : Bool}
    (low : check d s = true) (high : incidenceOK e t = true)
    (lengthD : d.visits.length=n) (lengthE : e.visits.length=n+4)
    (gn : g<n) (reg : Register d e (shift g) id)
    (small : Register (tiny p h r) e (fresh g) (fun i => d.cw.length+i)) :
    Wires (faceNext d) s e (T g) (L n g) (B n g) p h r (decide (g=0)) := by
  obtain ⟨lo,cycles⟩ := check_sound _ _ low
  have le := lo
  have nonzero : d.cw.length ≠ 0 := by
    intro bad
    simp [incidenceOK,bad] at le
    rw [le.1] at lengthD
    simp only [List.length_nil] at lengthD
    omega
  simp [incidenceOK,nonzero,flattenEq,tally] at le
  have len := le.1.1.1.1
  have present (x : Nat) (cap : x<2*n) : x ∈ s.flatten := by
    have z := le.2 x (by omega)
    apply List.count_pos_iff.mp
    omega
  have size : 4*e.cw.length ≤ 2*(n+4) := by
    by_cases z : e.cw.length=0
    · omega
    simp [incidenceOK,z] at high
    have l := high.1.1.1.1
    omega
  have base (i : Nat) (hi : i<2*n) :
      R e (T g (adjacent (2*n) i)) = (faceNext d i).map (T g) := by
    rw [arrow d (by omega),lengthD]
    exact conjugate lo high (shift_inj g) reg (by rw [lengthD]; exact adj_lt hi)
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i hi
    have k : i < 4 := by unfold ports at hi;split at hi <;> omega
    exact ite_eq_left k
  · intro x hx away y hit
    have cap : x < 2*n := by
      apply Nat.lt_of_not_ge
      intro bad
      simp [faceNext, show x ≥ 2*d.visits.length by omega] at hit
    have ub : T g x < 2*e.visits.length := by rw [old];split <;> omega
    rw [arrow e ub,lengthE,ordinary gn cap away,base x cap,hit]
    rfl
  · exact fun i hi => present _ (port_lt gn hi)
  · intro i hi act
    have m := edge gn hi act
    have k := step p h r (decide (g=0)) ⟨i,hi⟩ act
    dsimp only at k m ⊢
    rw [arrow e (by rw [lengthE]; exact m.1),lengthE,m.2]
    rcases k with ⟨bound,eq⟩|⟨lb,ub,eq,lb',ub'⟩
    · have cap : endpoint (decide (g=0)) i < 4 := by
        unfold ports at bound
        split at bound <;> omega
      rw [eq,ite_eq_left cap,ite_eq_left cap]
      exact base _ (port_lt gn bound)
    · rw [ite_eq_right (by omega),ite_eq_right (by omega)]
      let a := endpoint (decide (g=0)) i - 4
      have lim : a < 8 := by dsimp [a];omega
      have z := conjugate (tiny_ok p h r) high (fresh_inj g) small
        (p:=a) (by simpa [tiny] using lim)
      have c : R (tiny p h r) a = some (spin p h r a - 4) := chart p h r ⟨a,lim⟩
      rw [c] at z
      unfold L
      rw [ite_eq_right (Nat.not_lt.mpr lb'),eq]
      exact z
  · intro x hx
    rcases cover (x:=x) gn (by omega) with ⟨i,b,a⟩|a
    · exact .inl ⟨i,present _ b,a⟩
    exact .inr a

#print axioms link
end KT84.Wiring26
