import Fold
import Knots84

namespace KT84.Unknot84
open KT84.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def steps06 : List (Nat × Option V3) := [
  (372,none),(1,none),
  (343,none),(419,none),
  (2,none),(1,none),
  (309,none),(415,none),
  (412,none),(1,none),
  (187,none),(411,none),
  (332,none),(409,none),
  (46,none),(1,none),
  (253,none),(1,none),
  (187,none),(403,none)]

theorem part06 : SpaceEq knot06 knot07 :=
  KT84.Fold.part_sound (l := steps06) (by decide +kernel)

#print axioms part06
end KT84.Unknot84
