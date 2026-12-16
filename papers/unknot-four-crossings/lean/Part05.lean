import Fold
import Knots84

namespace KT84.Unknot84
open KT84.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def steps05 : List (Nat × Option V3) := [
  (386,some ⟨.ofNat 0,.ofNat 218103808,.ofNat 251658240⟩),(84,some ⟨.ofNat 0,.ofNat 222298112,.ofNat 251658240⟩),
  (352,some ⟨.ofNat 0,.ofNat 226492416,.ofNat 251658240⟩),(249,none),
  (1,none),(435,none),
  (435,none),(366,none),
  (433,none),(2,none),
  (1,none),(39,none),
  (429,none),(62,none),
  (1,none),(363,none),
  (425,none),(356,none),
  (423,none)]

theorem part05 : SpaceEq knot05 knot06 :=
  KT84.Fold.part_sound (l := steps05) (by decide +kernel)

#print axioms part05
end KT84.Unknot84
