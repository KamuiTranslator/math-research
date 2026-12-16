import KT84Plane_K75b
import KT84Moves_K82

/- KT03 R18 K83. Five of the fifteen duties of K75b are theorems now.
   The other ten remain a hypothesis. -/
namespace KT84.Actual
open H7.Raw H7.Raw.Local KT84.Surface

theorem reading_proper : ReadingProper := fun _ _ g r =>
  ⟨reading_signs g r,reading_labels g r⟩

structure Rest : Prop where
  exist : ReadingExists
  free : FreeSame
  face : TwoFace
  three : ThreeTurn
  down : DownValid
  loop : LoopValid
  lens : LensValid
  slide : SlideValid
  initial : InitialActual
  floor : WordBarrier

theorem parts_of (r : Rest) : Parts where
  exist := r.exist
  size := reading_size
  unique := reading_unique
  proper := reading_proper
  free := r.free
  one := one_loop
  two := two_down
  face := r.face
  three := r.three
  down := r.down
  loop := r.loop
  lens := r.lens
  slide := r.slide
  initial := r.initial
  floor := r.floor

theorem full_of (r : Rest) : FullClaim := full (parts_of r)

#print axioms reading_proper
#print axioms parts_of
#print axioms full_of
end KT84.Actual
