import Fold
import Knots84

namespace KT84.Unknot84
open KT84.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def steps08 : List (Nat × Option V3) := [
  (1,none),(147,none),
  (379,none),(262,none),
  (377,none),(340,none),
  (1,none),(99,none),
  (1,none),(337,none),
  (371,none),(100,none),
  (369,none),(238,none),
  (1,none),(101,none),
  (365,none),(336,none),
  (1,none),(289,none),
  (1,none),(103,none)]

theorem part08 : SpaceEq knot08 knot09 :=
  KT84.Fold.part_sound (l := steps08) (by decide +kernel)

#print axioms part08
end KT84.Unknot84
