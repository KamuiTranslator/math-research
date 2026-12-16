import Fold
import Knots84

namespace KT84.Unknot84
open KT84.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def steps13 : List (Nat × Option V3) := [
  (214,none),(1,none),
  (61,none),(1,none),
  (185,none),(1,none),
  (207,none),(247,none),
  (38,none),(1,none),
  (225,none),(1,none),
  (65,none),(241,none),
  (224,none),(239,none),
  (192,none),(1,none),
  (91,none),(1,none),
  (119,none),(233,none),
  (92,none),(231,none),
  (20,none),(1,none),
  (123,none),(227,none),
  (2,none),(1,none),
  (59,none),(223,none),
  (220,none),(1,none)]

theorem part13 : SpaceEq knot13 knot14 :=
  KT84.Fold.part_sound (l := steps13) (by decide +kernel)

#print axioms part13
end KT84.Unknot84
