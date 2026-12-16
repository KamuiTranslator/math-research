import Joined
import KT84Three_K107b

/- ThreeTurn put into KT84.Joined. One duty, TwoFace, remains a hypothesis,
   so this is not the full claim. -/
namespace KT84.JoinedOne
open KT84.Actual

theorem full_of_face (face : TwoFace) : FullClaim := KT84.Joined.full_of_two face three_turn

#print axioms full_of_face
end KT84.JoinedOne
