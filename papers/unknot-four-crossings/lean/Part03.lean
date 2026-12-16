import Fold
import Knots84

namespace KT84.Unknot84
open KT84.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def steps03 : List (Nat × Option V3) := [
  (295,some ⟨.ofNat 0,.ofNat 54525952,.ofNat 251658240⟩),(364,some ⟨.ofNat 0,.ofNat 58720256,.ofNat 251658240⟩),
  (67,some ⟨.ofNat 0,.ofNat 62914560,.ofNat 251658240⟩),(338,some ⟨.ofNat 0,.ofNat 67108864,.ofNat 251658240⟩),
  (135,some ⟨.ofNat 0,.ofNat 71303168,.ofNat 251658240⟩),(336,some ⟨.ofNat 0,.ofNat 75497472,.ofNat 251658240⟩),
  (16,some ⟨.ofNat 0,.ofNat 79691776,.ofNat 251658240⟩),(358,some ⟨.ofNat 0,.ofNat 83886080,.ofNat 251658240⟩),
  (52,some ⟨.ofNat 0,.ofNat 88080384,.ofNat 251658240⟩),(322,some ⟨.ofNat 0,.ofNat 92274688,.ofNat 251658240⟩),
  (118,some ⟨.ofNat 0,.ofNat 96468992,.ofNat 251658240⟩),(16,some ⟨.ofNat 0,.ofNat 100663296,.ofNat 251658240⟩),
  (295,some ⟨.ofNat 0,.ofNat 104857600,.ofNat 251658240⟩),(368,some ⟨.ofNat 0,.ofNat 109051904,.ofNat 251658240⟩),
  (148,some ⟨.ofNat 0,.ofNat 113246208,.ofNat 251658240⟩),(294,some ⟨.ofNat 0,.ofNat 117440512,.ofNat 251658240⟩),
  (13,some ⟨.ofNat 0,.ofNat 121634816,.ofNat 251658240⟩),(33,some ⟨.ofNat 0,.ofNat 125829120,.ofNat 251658240⟩),
  (118,some ⟨.ofNat 0,.ofNat 130023424,.ofNat 251658240⟩),(343,some ⟨.ofNat 0,.ofNat 134217728,.ofNat 251658240⟩)]

theorem part03 : SpaceEq knot03 knot04 :=
  KT84.Fold.part_sound (l := steps03) (by decide +kernel)

#print axioms part03
end KT84.Unknot84
