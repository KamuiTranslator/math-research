import KT84Link_K83
import KT84Loop_K85

/- KT03 R19 K86. LoopValid is a theorem, and DownValid is reduced to the
   removal of two crossings. Nine duties remain a hypothesis. -/
namespace KT84.Actual
open H7.Raw H7.Raw.Local KT84.Surface

theorem loop_valid : LoopValid := fun _ _ s size v g =>
  KT84.KinkValid.up_one s size v g.signs g.labels

/-- What is left of DownValid: move II downward. -/
def PairDown : Prop :=
  ∀ hi lo, Down hi lo → crossings hi = crossings lo+2 → Valid hi → Fit lo → Valid lo

theorem down_valid (ob : PairDown) : DownValid := by
  intro hi lo s v g
  rcases up_size (undo s) with size | size
  · exact KT84.KinkValid.down_one s size v g.signs g.labels
  · exact ob hi lo s size v g

structure Rest9 : Prop where
  exist : ReadingExists
  free : FreeSame
  face : TwoFace
  three : ThreeTurn
  pair : PairDown
  lens : LensValid
  slide : SlideValid
  initial : InitialActual
  floor : WordBarrier

theorem rest_of (r : Rest9) : Rest where
  exist := r.exist
  free := r.free
  face := r.face
  three := r.three
  down := down_valid r.pair
  loop := loop_valid
  lens := r.lens
  slide := r.slide
  initial := r.initial
  floor := r.floor

theorem full_of_nine (r : Rest9) : FullClaim := full_of (rest_of r)

#print axioms loop_valid
#print axioms down_valid
#print axioms full_of_nine
end KT84.Actual
