import Fold
import Knots84

namespace KT84.Unknot84
open KT84.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def steps01 : List (Nat × Option V3) := [
  (241,some ⟨.ofNat 0,.negSucc 130023423,.ofNat 251658240⟩),(325,some ⟨.ofNat 0,.negSucc 125829119,.ofNat 251658240⟩),
  (341,some ⟨.ofNat 0,.negSucc 121634815,.ofNat 251658240⟩),(119,some ⟨.ofNat 0,.negSucc 117440511,.ofNat 251658240⟩),
  (212,some ⟨.ofNat 0,.negSucc 113246207,.ofNat 251658240⟩),(48,some ⟨.ofNat 0,.negSucc 109051903,.ofNat 251658240⟩),
  (116,some ⟨.ofNat 0,.negSucc 104857599,.ofNat 251658240⟩),(342,some ⟨.ofNat 0,.negSucc 100663295,.ofNat 251658240⟩),
  (242,some ⟨.ofNat 0,.negSucc 96468991,.ofNat 251658240⟩),(90,some ⟨.ofNat 0,.negSucc 92274687,.ofNat 251658240⟩),
  (311,some ⟨.ofNat 0,.negSucc 88080383,.ofNat 251658240⟩),(51,some ⟨.ofNat 0,.negSucc 83886079,.ofNat 251658240⟩),
  (347,some ⟨.ofNat 0,.negSucc 79691775,.ofNat 251658240⟩),(80,some ⟨.ofNat 0,.negSucc 75497471,.ofNat 251658240⟩),
  (216,some ⟨.ofNat 0,.negSucc 71303167,.ofNat 251658240⟩),(70,some ⟨.ofNat 0,.negSucc 67108863,.ofNat 251658240⟩),
  (297,some ⟨.ofNat 0,.negSucc 62914559,.ofNat 251658240⟩),(42,some ⟨.ofNat 0,.negSucc 58720255,.ofNat 251658240⟩),
  (81,some ⟨.ofNat 0,.negSucc 54525951,.ofNat 251658240⟩),(41,some ⟨.ofNat 0,.negSucc 50331647,.ofNat 251658240⟩),
  (276,some ⟨.ofNat 0,.negSucc 46137343,.ofNat 251658240⟩),(242,some ⟨.ofNat 0,.negSucc 41943039,.ofNat 251658240⟩),
  (107,some ⟨.ofNat 0,.negSucc 37748735,.ofNat 251658240⟩)]

theorem part01 : SpaceEq knot01 knot02 :=
  KT84.Fold.part_sound (l := steps01) (by decide +kernel)

#print axioms part01
end KT84.Unknot84
