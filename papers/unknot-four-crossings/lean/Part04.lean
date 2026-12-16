import Fold
import Knots84

namespace KT84.Unknot84
open KT84.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def steps04 : List (Nat × Option V3) := [
  (398,some ⟨.ofNat 0,.ofNat 138412032,.ofNat 251658240⟩),(392,some ⟨.ofNat 0,.ofNat 142606336,.ofNat 251658240⟩),
  (32,some ⟨.ofNat 0,.ofNat 146800640,.ofNat 251658240⟩),(321,some ⟨.ofNat 0,.ofNat 150994944,.ofNat 251658240⟩),
  (30,some ⟨.ofNat 0,.ofNat 155189248,.ofNat 251658240⟩),(94,some ⟨.ofNat 0,.ofNat 159383552,.ofNat 251658240⟩),
  (304,some ⟨.ofNat 0,.ofNat 163577856,.ofNat 251658240⟩),(161,some ⟨.ofNat 0,.ofNat 167772160,.ofNat 251658240⟩),
  (296,some ⟨.ofNat 0,.ofNat 171966464,.ofNat 251658240⟩),(34,some ⟨.ofNat 0,.ofNat 176160768,.ofNat 251658240⟩),
  (128,some ⟨.ofNat 0,.ofNat 180355072,.ofNat 251658240⟩),(396,some ⟨.ofNat 0,.ofNat 184549376,.ofNat 251658240⟩),
  (274,some ⟨.ofNat 0,.ofNat 188743680,.ofNat 251658240⟩),(59,some ⟨.ofNat 0,.ofNat 192937984,.ofNat 251658240⟩),
  (405,some ⟨.ofNat 0,.ofNat 197132288,.ofNat 251658240⟩),(94,some ⟨.ofNat 0,.ofNat 201326592,.ofNat 251658240⟩),
  (65,some ⟨.ofNat 0,.ofNat 205520896,.ofNat 251658240⟩),(374,some ⟨.ofNat 0,.ofNat 209715200,.ofNat 251658240⟩),
  (28,some ⟨.ofNat 0,.ofNat 213909504,.ofNat 251658240⟩)]

theorem part04 : SpaceEq knot04 knot05 :=
  KT84.Fold.part_sound (l := steps04) (by decide +kernel)

#print axioms part04
end KT84.Unknot84
