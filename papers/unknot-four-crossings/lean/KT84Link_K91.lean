import KT84Link_K86
import KT84Unlens_K90

/- KT03 R20 K91. DownValid is a theorem. Eight duties remain a hypothesis. -/
namespace KT84.Actual
open H7.Raw H7.Raw.Local KT84.Surface

theorem pair_down : PairDown := fun _ _ s size v g =>
  KT84.Unlens.down_two s size v g.signs g.labels

structure Rest8 : Prop where
  exist : ReadingExists
  free : FreeSame
  face : TwoFace
  three : ThreeTurn
  lens : LensValid
  slide : SlideValid
  initial : InitialActual
  floor : WordBarrier

theorem nine_of (r : Rest8) : Rest9 where
  exist := r.exist
  free := r.free
  face := r.face
  three := r.three
  pair := pair_down
  lens := r.lens
  slide := r.slide
  initial := r.initial
  floor := r.floor

theorem full_of_eight (r : Rest8) : FullClaim := full_of_nine (nine_of r)

#print axioms pair_down
#print axioms full_of_eight
end KT84.Actual
