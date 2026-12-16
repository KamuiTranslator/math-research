import KT84Link_K99
import KT84Free_K104

/- KT03 R25 K105. FreeSame is a theorem. Four duties remain a hypothesis.
   WordBarrier has its own proof outside this file. -/
namespace KT84.Actual
open H7.Raw H7.Raw.Local KT84.Surface

structure Rest4 : Prop where
  face : TwoFace
  three : ThreeTurn
  initial : InitialActual
  floor : WordBarrier

theorem five_of (r : Rest4) : Rest5 where
  free := free_same
  face := r.face
  three := r.three
  initial := r.initial
  floor := r.floor

theorem full_of_four (r : Rest4) : FullClaim := full_of_five (five_of r)

#print axioms full_of_four
end KT84.Actual
