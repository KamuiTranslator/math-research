import Segment

namespace KT84.Reverse
open H7.Raw H7.Raw.Local KT84.Surface KT84.Kernel KT84.Guarded

/-- J joins ports along a traversal edge, E exchanges the two ports of
    one encounter, and S carries old encounter positions to new ones.
    A recorded face successor is an equation for the rotation R after J. -/
theorem corner {A : Type} (J E S R R' : A → A) {a b : A}
    (jj : ∀ i, J (J i) = i) (ee : ∀ i, E (E i) = i)
    (se : ∀ i, S (E i) = E (S i)) (re : ∀ i, R (E i) = E (R i))
    (conj : ∀ i, R' (S i) = S (R i))
    (old : R (J a) = b)
    (endA : S (J a) = E a) (startB : S b = E (J b)) :
    R' (J (J a)) = J b := by
  have way : S (E (J a)) = a := by rw [se,endA,ee]
  calc
    R' (J (J a)) = R' a := congrArg R' (jj a)
    _ = R' (S (E (J a))) := congrArg R' way.symm
    _ = S (R (E (J a))) := conj _
    _ = J b := by rw [re,old,se,startB,ee]

theorem cycle {A : Type} (J E S R R' : A → A) (a b c : A)
    (jj : ∀ i, J (J i) = i) (ee : ∀ i, E (E i) = i)
    (se : ∀ i, S (E i) = E (S i)) (re : ∀ i, R (E i) = E (R i))
    (conj : ∀ i, R' (S i) = S (R i))
    (starts : ∀ i ∈ [a,b,c], S i = E (J i))
    (ends : ∀ i ∈ [a,b,c], S (J i) = E i)
    (old : R (J a) = b ∧ R (J b) = c ∧ R (J c) = a) :
    R' (J (J a)) = J b ∧ R' (J (J b)) = J c ∧ R' (J (J c)) = J a :=
  ⟨corner J E S R R' jj ee se re conj old.1 (ends a (by simp)) (starts b (by simp)),
   corner J E S R R' jj ee se re conj old.2.1 (ends b (by simp)) (starts c (by simp)),
   corner J E S R R' jj ee se re conj old.2.2 (ends c (by simp)) (starts a (by simp))⟩

def J (d : Diagram) (p : Nat) : Nat :=
  let width := 2*d.visits.length
  if p%2=1 then (p+1)%width else (p+width-1)%width

set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

theorem seam_j : [0,293,180].map (J seamHigh) = [347,294,179] := by decide +kernel
theorem seam_inverse :
    triangle landing 347 294 179 = true ∧ output landing 347 294 179 = seamHigh ∧
    triangle landing 179 294 347 = false := by decide +kernel

theorem reverse_direct : directTriangle landing seamHigh := by
  obtain ⟨ok,dst,_⟩ := seam_inverse
  exact ⟨landing,347,294,179,KT84.Piece04.v_landing,same_refl _,ok,
    dst.symm ▸ KT84.Piece04.v_seamHigh,dst.symm ▸ same_refl seamHigh⟩

#print axioms corner
#print axioms cycle
#print axioms seam_j
#print axioms seam_inverse
#print axioms reverse_direct
end KT84.Reverse
