import KT84Link_K105
import Floor87
import Initial84

/- WordBarrier and InitialActual put into the link file of room 03. Two
   duties remain a hypothesis, so this is not the full claim. -/
namespace KT84.Joined
open KT84.Actual

theorem full_of_two (face : TwoFace) (three : ThreeTurn) : FullClaim :=
  full_of_four ⟨face,three,KT84.Unknot84.initial,KT84.Floor87.floor⟩

#print axioms full_of_two
end KT84.Joined
