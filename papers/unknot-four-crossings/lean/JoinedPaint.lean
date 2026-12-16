import JoinedOne
import LensFace

/- TwoFace put into KT84.JoinedOne. One statement, Paint, remains a
   hypothesis, so this is not the full claim. -/
namespace KT84.JoinedPaint
open KT84.Actual

theorem full_of_paint (paint : Paint) : FullClaim :=
  KT84.JoinedOne.full_of_face (KT84.FaceII.two_face paint)

#print axioms full_of_paint
end KT84.JoinedPaint
