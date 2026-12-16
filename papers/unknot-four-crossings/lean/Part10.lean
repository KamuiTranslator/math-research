import Fold
import Knots84

namespace KT84.Unknot84
open KT84.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def steps10 : List (Nat × Option V3) := [
  (15,none),(1,none),
  (99,none),(333,none),
  (256,none),(1,none),
  (55,none),(329,none),
  (174,none),(1,none),
  (257,none),(325,none),
  (102,none),(1,none),
  (189,none),(321,none),
  (292,none),(319,none),
  (212,none),(1,none),
  (41,none),(1,none),
  (43,none),(313,none),
  (274,none)]

theorem part10 : SpaceEq knot10 knot11 :=
  KT84.Fold.part_sound (l := steps10) (by decide +kernel)

#print axioms part10
end KT84.Unknot84
