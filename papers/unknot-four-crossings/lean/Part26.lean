import Fold
import Knots84

namespace KT84.Unknot84
open KT84.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def steps26 : List (Nat × Option V3) := [
  (126,none),(1,some ⟨.ofNat 0,.ofNat 63963136,.ofNat 251658240⟩),
  (126,none),(83,some ⟨.ofNat 82514,.negSucc 175636479,.ofNat 251760079⟩),
  (126,none),(1,some ⟨.ofNat 0,.negSucc 185597951,.ofNat 251658240⟩),
  (126,none),(116,some ⟨.ofNat 186519499,.negSucc 109051903,.ofNat 479449263⟩),
  (126,none),(20,some ⟨.negSucc 1206594,.negSucc 133693439,.ofNat 253373517⟩),
  (126,none),(1,some ⟨.ofNat 0,.negSucc 71303167,.ofNat 251658240⟩),
  (126,none),(107,some ⟨.ofNat 1218319,.negSucc 109576191,.ofNat 253365210⟩),
  (126,none),(1,some ⟨.ofNat 0,.negSucc 123207679,.ofNat 251658240⟩),
  (126,none),(118,some ⟨.ofNat 160891502,.negSucc 150994943,.ofNat 463619437⟩),
  (126,none),(125,none),
  (124,none),(34,some ⟨.negSucc 143889,.ofNat 117440512,.ofNat 253750450⟩),
  (124,none),(1,some ⟨.ofNat 0,.ofNat 127926272,.ofNat 251658240⟩),
  (124,none),(74,some ⟨.ofNat 158732501,.negSucc 138412031,.ofNat 462667054⟩),
  (124,none),(1,none),
  (0,none),(38,some ⟨.ofNat 157370936,.negSucc 159383551,.ofNat 461175475⟩),
  (122,none),(69,some ⟨.ofNat 1351515,.negSucc 107216895,.ofNat 298300295⟩),
  (122,none),(19,some ⟨.ofNat 27722128,.negSucc 35651583,.ofNat 288538291⟩),
  (122,none),(121,none),
  (120,none),(113,some ⟨.ofNat 111161998,.negSucc 27262975,.ofNat 466981826⟩),
  (120,none),(13,some ⟨.ofNat 2646491,.negSucc 20971519,.ofNat 343894969⟩),
  (120,none),(29,some ⟨.ofNat 163747280,.negSucc 39845887,.ofNat 469581794⟩),
  (120,none),(112,some ⟨.ofNat 1218319,.negSucc 105381887,.ofNat 253365210⟩),
  (120,none),(1,some ⟨.ofNat 0,.negSucc 87556095,.ofNat 251658240⟩),
  (120,none),(53,some ⟨.negSucc 5251,.ofNat 231997440,.ofNat 251664527⟩),
  (120,none),(1,some ⟨.ofNat 0,.ofNat 224919552,.ofNat 251658240⟩),
  (120,none),(1,some ⟨.ofNat 65342,.ofNat 219676672,.ofNat 251544617⟩),
  (120,none),(1,some ⟨.ofNat 0,.ofNat 214433792,.ofNat 251658240⟩),
  (120,none),(3,some ⟨.ofNat 1164670,.ofNat 45613056,.ofNat 249914225⟩),
  (120,none),(1,some ⟨.ofNat 0,.ofNat 40370176,.ofNat 251658240⟩),
  (120,none),(0,some ⟨.negSucc 958,.ofNat 131072000,.ofNat 251573311⟩),
  (120,none),(1,some ⟨.ofNat 56371,.ofNat 131072000,.ofNat 251721771⟩),
  (120,none),(48,some ⟨.ofNat 605338,.ofNat 28114944,.ofNat 253666128⟩),
  (120,none),(1,some ⟨.ofNat 0,.ofNat 31064064,.ofNat 251658240⟩)]

theorem part26 : SpaceEq knot26 knot27 :=
  KT84.Fold.part_sound (l := steps26) (by decide +kernel)

#print axioms part26
end KT84.Unknot84
