import KT84Link_K91
import KT84Lens_K94

/- KT03 R21 K95. LensValid is a theorem. Seven duties remain a hypothesis. -/
namespace KT84.Actual
open H7.Raw H7.Raw.Local KT84.Surface

theorem lens_valid : LensValid := by
  intro lo hi ne f val fit
  rcases f with ⟨e,_⟩ | ⟨i,j,p,h,r,le,cap,word,room⟩
  · exact absurd e ne
  · exact KT84.Lens.up_two val fit.signs fit.labels le cap word room

structure Rest7 : Prop where
  exist : ReadingExists
  free : FreeSame
  face : TwoFace
  three : ThreeTurn
  slide : SlideValid
  initial : InitialActual
  floor : WordBarrier

theorem eight_of (r : Rest7) : Rest8 where
  exist := r.exist
  free := r.free
  face := r.face
  three := r.three
  lens := lens_valid
  slide := r.slide
  initial := r.initial
  floor := r.floor

theorem full_of_seven (r : Rest7) : FullClaim := full_of_eight (eight_of r)

#print axioms lens_valid
#print axioms full_of_seven
end KT84.Actual
