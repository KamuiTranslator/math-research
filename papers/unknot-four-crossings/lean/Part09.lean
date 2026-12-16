import Fold
import Knots84

namespace KT84.Unknot84
open KT84.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def steps09 : List (Nat × Option V3) := [
  (359,none),(290,none),
  (357,none),(18,none),
  (1,none),(295,none),
  (1,none),(53,none),
  (1,none),(63,none),
  (349,none),(254,none),
  (1,none),(27,none),
  (1,none),(319,none),
  (1,none),(65,none),
  (1,none),(339,none),
  (339,none),(240,none),
  (1,none)]

theorem part09 : SpaceEq knot09 knot10 :=
  KT84.Fold.part_sound (l := steps09) (by decide +kernel)

#print axioms part09
end KT84.Unknot84
