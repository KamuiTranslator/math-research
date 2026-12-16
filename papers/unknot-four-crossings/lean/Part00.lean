import Fold
import Knots84

namespace KT84.Unknot84
open KT84.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def steps00 : List (Nat × Option V3) := [
  (253,some ⟨.ofNat 0,.negSucc 230686719,.ofNat 251658240⟩),(67,some ⟨.ofNat 0,.negSucc 226492415,.ofNat 251658240⟩),
  (269,some ⟨.ofNat 0,.negSucc 222298111,.ofNat 251658240⟩),(40,some ⟨.ofNat 0,.negSucc 218103807,.ofNat 251658240⟩),
  (313,some ⟨.ofNat 0,.negSucc 213909503,.ofNat 251658240⟩),(51,some ⟨.ofNat 0,.negSucc 209715199,.ofNat 251658240⟩),
  (282,some ⟨.ofNat 0,.negSucc 205520895,.ofNat 251658240⟩),(263,some ⟨.ofNat 0,.negSucc 201326591,.ofNat 251658240⟩),
  (22,some ⟨.ofNat 0,.negSucc 197132287,.ofNat 251658240⟩),(84,some ⟨.ofNat 0,.negSucc 192937983,.ofNat 251658240⟩),
  (210,some ⟨.ofNat 0,.negSucc 188743679,.ofNat 251658240⟩),(161,some ⟨.ofNat 0,.negSucc 184549375,.ofNat 251658240⟩),
  (232,some ⟨.ofNat 0,.negSucc 180355071,.ofNat 251658240⟩),(314,some ⟨.ofNat 0,.negSucc 176160767,.ofNat 251658240⟩),
  (319,some ⟨.ofNat 0,.negSucc 171966463,.ofNat 251658240⟩),(141,some ⟨.ofNat 0,.negSucc 167772159,.ofNat 251658240⟩),
  (309,some ⟨.ofNat 0,.negSucc 163577855,.ofNat 251658240⟩),(266,some ⟨.ofNat 0,.negSucc 159383551,.ofNat 251658240⟩),
  (322,some ⟨.ofNat 0,.negSucc 155189247,.ofNat 251658240⟩),(89,some ⟨.ofNat 0,.negSucc 150994943,.ofNat 251658240⟩),
  (326,some ⟨.ofNat 0,.negSucc 146800639,.ofNat 251658240⟩),(22,some ⟨.ofNat 0,.negSucc 142606335,.ofNat 251658240⟩),
  (22,some ⟨.ofNat 0,.negSucc 138412031,.ofNat 251658240⟩),(73,some ⟨.ofNat 0,.negSucc 134217727,.ofNat 251658240⟩)]

theorem part00 : SpaceEq knot00 knot01 :=
  KT84.Fold.part_sound (l := steps00) (by decide +kernel)

#print axioms part00
end KT84.Unknot84
