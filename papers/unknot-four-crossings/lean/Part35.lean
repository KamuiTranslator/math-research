import Fold
import Knots84

namespace KT84.Unknot84
open KT84.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def steps35 : List (Nat × Option V3) := [
  (0,none),(21,some ⟨.ofNat 1217634,.ofNat 38207488,.ofNat 249950782⟩),
  (94,none),(1,some ⟨.ofNat 0,.ofNat 42729472,.ofNat 251658240⟩),
  (94,none),(1,some ⟨.negSucc 304408,.ofNat 47284224,.ofNat 252085105⟩),
  (94,none),(1,some ⟨.ofNat 0,.ofNat 51838976,.ofNat 251658240⟩),
  (94,none),(78,some ⟨.negSucc 9161623,.ofNat 203161600,.ofNat 293125559⟩),
  (94,none),(32,some ⟨.ofNat 3235,.negSucc 141747199,.ofNat 251665766⟩),
  (94,none),(1,some ⟨.ofNat 0,.negSucc 141289471,.ofNat 251658240⟩),
  (94,none),(23,some ⟨.ofNat 129249,.negSucc 130481663,.ofNat 251636453⟩),
  (94,none),(1,some ⟨.ofNat 0,.negSucc 141032447,.ofNat 251658240⟩),
  (94,none),(66,some ⟨.negSucc 11191447,.ofNat 41549824,.ofNat 270317285⟩),
  (94,none),(9,some ⟨.ofNat 284091839,.negSucc 152043519,.ofNat 803592176⟩),
  (94,none),(85,some ⟨.negSucc 687903131,.ofNat 134021120,.ofNat 3372272846⟩),
  (94,none),(1,some ⟨.negSucc 689278197,.ofNat 134021120,.ofNat 3371969411⟩),
  (94,none),(17,some ⟨.negSucc 696270,.negSucc 112066559,.ofNat 252521257⟩),
  (94,none),(1,none),
  (92,none),(69,some ⟨.negSucc 177446969,.ofNat 190447616,.ofNat 620098590⟩),
  (92,none),(25,some ⟨.negSucc 278079457,.negSucc 140509183,.ofNat 126093682⟩),
  (92,none),(5,some ⟨.ofNat 128707535,.negSucc 27262975,.ofNat 456976546⟩),
  (92,none),(76,some ⟨.negSucc 1220320,.negSucc 27656191,.ofNat 253363779⟩),
  (92,none),(1,some ⟨.ofNat 0,.negSucc 65798143,.ofNat 251658240⟩),
  (92,none),(17,some ⟨.ofNat 1259570,.negSucc 121634815,.ofNat 253335002⟩),
  (92,none),(1,some ⟨.ofNat 0,.negSucc 143654911,.ofNat 251658240⟩),
  (92,none),(3,some ⟨.ofNat 124718,.negSucc 60358655,.ofNat 251698554⟩),
  (92,none),(1,some ⟨.ofNat 0,.negSucc 76677119,.ofNat 251658240⟩),
  (92,none),(20,some ⟨.ofNat 2899293907,.negSucc 75825151,.ofNat 4469681511⟩),
  (92,none),(8,some ⟨.ofNat 27470,.ofNat 119537664,.ofNat 251676105⟩),
  (92,none),(1,some ⟨.ofNat 0,.ofNat 249561088,.ofNat 251658240⟩),
  (92,none),(89,some ⟨.ofNat 164165,.negSucc 203816959,.ofNat 252156164⟩),
  (92,none),(1,some ⟨.ofNat 0,.negSucc 204210175,.ofNat 251658240⟩),
  (92,none),(82,some ⟨.negSucc 66691634,.negSucc 161480703,.ofNat 130372971⟩),
  (92,none),(34,some ⟨.negSucc 1138026,.ofNat 124583936,.ofNat 253419757⟩),
  (92,none),(1,some ⟨.ofNat 0,.ofNat 116523008,.ofNat 251658240⟩),
  (92,none),(58,some ⟨.negSucc 53495801,.negSucc 111149055,.ofNat 493751834⟩),
  (92,none),(56,some ⟨.negSucc 1143414,.ofNat 251658240,.ofNat 253416264⟩),
  (92,none),(1,some ⟨.ofNat 0,.ofNat 255852544,.ofNat 251658240⟩),
  (92,none),(35,some ⟨.ofNat 31982,.ofNat 112984064,.ofNat 251665374⟩),
  (92,none),(1,some ⟨.ofNat 0,.ofNat 236978176,.ofNat 251658240⟩),
  (92,none),(71,some ⟨.ofNat 140,.ofNat 201785344,.ofNat 251658025⟩),
  (92,none),(1,some ⟨.ofNat 0,.ofNat 202768384,.ofNat 251658240⟩),
  (92,none),(91,some ⟨.negSucc 1220320,.negSucc 73957375,.ofNat 253363779⟩),
  (92,none),(1,some ⟨.ofNat 0,.negSucc 82116607,.ofNat 251658240⟩),
  (92,none),(65,some ⟨.ofNat 1172792,.ofNat 51265536,.ofNat 249919676⟩),
  (92,none),(1,some ⟨.ofNat 0,.ofNat 52985856,.ofNat 251658240⟩),
  (92,none),(42,some ⟨.negSucc 193398070,.negSucc 140509183,.ofNat 487649403⟩)]

theorem part35 : SpaceEq knot35 knot36 :=
  KT84.Fold.part_sound (l := steps35) (by decide +kernel)

#print axioms part35
end KT84.Unknot84
