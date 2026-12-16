import Fold
import Knots84

namespace KT84.Unknot84
open KT84.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def steps07 : List (Nat × Option V3) := [
  (254,none),(401,none),
  (76,none),(1,none),
  (33,none),(1,none),
  (291,none),(395,none),
  (36,none),(393,none),
  (330,none),(1,none),
  (65,none),(389,none),
  (96,none),(387,none),
  (298,none),(385,none),
  (58,none),(1,none),
  (261,none)]

theorem part07 : SpaceEq knot07 knot08 :=
  KT84.Fold.part_sound (l := steps07) (by decide +kernel)

#print axioms part07
end KT84.Unknot84
