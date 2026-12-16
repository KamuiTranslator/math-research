import Fold
import Knots84

namespace KT84.Unknot84
open KT84.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def steps12 : List (Nat × Option V3) := [
  (262,none),(1,none),
  (77,none),(1,none),
  (175,none),(279,none),
  (78,none),(277,none),
  (258,none),(1,none),
  (41,none),(1,none),
  (179,none),(271,none),
  (124,none),(1,none),
  (171,none),(1,none),
  (39,none),(265,none),
  (172,none),(263,none),
  (40,none),(1,none),
  (87,none),(1,none),
  (151,none),(257,none),
  (88,none),(255,none)]

theorem part12 : SpaceEq knot12 knot13 :=
  KT84.Fold.part_sound (l := steps12) (by decide +kernel)

#print axioms part12
end KT84.Unknot84
