import KT84Link_K95
import KT84Slide_K96b

/- KT03 R22 K97b. SlideValid is a theorem. Six duties remain a hypothesis. -/
namespace KT84.Actual
open H7.Raw H7.Raw.Local KT84.Surface

theorem slide_holds : SlideValid := by
  intro a p q r val ok
  exact KT84.Slide.slide_valid val ok

structure Rest6 : Prop where
  exist : ReadingExists
  free : FreeSame
  face : TwoFace
  three : ThreeTurn
  initial : InitialActual
  floor : WordBarrier

theorem seven_of (r : Rest6) : Rest7 where
  exist := r.exist
  free := r.free
  face := r.face
  three := r.three
  slide := slide_holds
  initial := r.initial
  floor := r.floor

theorem full_of_six (r : Rest6) : FullClaim := full_of_seven (seven_of r)

#print axioms slide_holds
#print axioms full_of_six
end KT84.Actual
