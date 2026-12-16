import KT84Link_K97b
import KT84Read_K98

/- KT03 R23 K99. ReadingExists is a theorem. Five duties remain a hypothesis. -/
namespace KT84.Actual
open H7.Raw H7.Raw.Local KT84.Surface

structure Rest5 : Prop where
  free : FreeSame
  face : TwoFace
  three : ThreeTurn
  initial : InitialActual
  floor : WordBarrier

theorem six_of (r : Rest5) : Rest6 where
  exist := reading_exists
  free := r.free
  face := r.face
  three := r.three
  initial := r.initial
  floor := r.floor

theorem full_of_five (r : Rest5) : FullClaim := full_of_six (six_of r)

#print axioms full_of_five
end KT84.Actual
