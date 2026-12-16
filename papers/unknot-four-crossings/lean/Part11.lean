import Fold
import Knots84

namespace KT84.Unknot84
open KT84.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def steps11 : List (Nat × Option V3) := [
  (1,none),(13,none),
  (1,none),(275,none),
  (307,none),(304,none),
  (1,none),(39,none),
  (303,none),(170,none),
  (1,none),(227,none),
  (299,none),(78,none),
  (297,none),(252,none),
  (295,none),(266,none),
  (293,none),(102,none),
  (1,none),(223,none),
  (289,none),(232,none),
  (287,none),(62,none),
  (285,none)]

theorem part11 : SpaceEq knot11 knot12 :=
  KT84.Fold.part_sound (l := steps11) (by decide +kernel)

#print axioms part11
end KT84.Unknot84
