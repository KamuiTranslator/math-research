import Fold
import Knots84

namespace KT84.Unknot84
open KT84.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def steps19 : List (Nat × Option V3) := [
  (0,none),(118,none),
  (168,none),(112,some ⟨.ofNat 1335337,.negSucc 122159103,.ofNat 253275312⟩),
  (168,none),(1,some ⟨.ofNat 0,.negSucc 118489087,.ofNat 251658240⟩),
  (168,none),(1,some ⟨.negSucc 1335336,.negSucc 116916223,.ofNat 250041168⟩),
  (168,none),(1,some ⟨.ofNat 0,.negSucc 115343359,.ofNat 251658240⟩),
  (168,none),(81,some ⟨.negSucc 937241,.ofNat 206045184,.ofNat 253534306⟩),
  (168,none),(1,some ⟨.ofNat 0,.ofNat 214958080,.ofNat 251658240⟩),
  (168,none),(166,some ⟨.ofNat 949259,.ofNat 160432128,.ofNat 262100944⟩),
  (168,none),(66,none),
  (166,none),(100,none),
  (164,none),(126,some ⟨.negSucc 761653,.negSucc 86507519,.ofNat 253612192⟩),
  (164,none),(1,some ⟨.ofNat 0,.negSucc 118489087,.ofNat 251658240⟩),
  (164,none),(130,some ⟨.ofNat 4148846,.negSucc 112197631,.ofNat 256387880⟩),
  (164,none),(163,none),
  (162,none),(154,some ⟨.ofNat 437508,.negSucc 90177535,.ofNat 253709248⟩),
  (162,none),(1,some ⟨.ofNat 0,.negSucc 83886079,.ofNat 251658240⟩),
  (162,none),(86,some ⟨.negSucc 755969854,.ofNat 190316544,.ofNat 2596986051⟩),
  (162,none),(1,some ⟨.negSucc 3439379,.ofNat 190316544,.ofNat 263489216⟩),
  (162,none),(105,some ⟨.ofNat 2724995,.negSucc 20971519,.ofNat 343892683⟩),
  (162,none),(135,some ⟨.ofNat 114158199,.negSucc 83886079,.ofNat 470058478⟩),
  (162,none),(9,some ⟨.ofNat 10666603,.negSucc 188743679,.ofNat 274451710⟩),
  (162,none),(161,none),
  (0,none),(85,some ⟨.negSucc 473417,.negSucc 49283071,.ofNat 253701258⟩),
  (160,none),(1,some ⟨.ofNat 0,.negSucc 132120575,.ofNat 251658240⟩),
  (160,none)]

theorem part19 : SpaceEq knot19 knot20 :=
  KT84.Fold.part_sound (l := steps19) (by decide +kernel)

#print axioms part19
end KT84.Unknot84
