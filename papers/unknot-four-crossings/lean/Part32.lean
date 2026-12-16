import Fold
import Knots84

namespace KT84.Unknot84
open KT84.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def steps32 : List (Nat × Option V3) := [
  (1,some ⟨.ofNat 0,.negSucc 131334143,.ofNat 251658240⟩),(106,none),
  (92,some ⟨.negSucc 235968977,.negSucc 147849215,.ofNat 638328512⟩),(106,none),
  (25,some ⟨.negSucc 43165125,.ofNat 168034304,.ofNat 307751214⟩),(106,none),
  (80,some ⟨.ofNat 1275229,.negSucc 123600895,.ofNat 253323123⟩),(106,none),
  (1,some ⟨.ofNat 0,.negSucc 108003327,.ofNat 251658240⟩),(106,none),
  (78,some ⟨.negSucc 193398070,.negSucc 140509183,.ofNat 487649403⟩),(106,none),
  (61,some ⟨.negSucc 401412649,.negSucc 17825791,.ofNat 2035774851⟩),(106,none),
  (38,some ⟨.ofNat 34889,.negSucc 141541375,.ofNat 251784583⟩),(106,none),
  (1,some ⟨.ofNat 0,.negSucc 141000703,.ofNat 251658240⟩),(106,none),
  (74,some ⟨.negSucc 10126593,.ofNat 148111360,.ofNat 281994238⟩),(106,none),
  (1,some ⟨.negSucc 10596474,.ofNat 148111360,.ofNat 281833319⟩),(106,none),
  (1,some ⟨.negSucc 10830464,.ofNat 148111360,.ofNat 281750128⟩),(106,none),
  (1,some ⟨.negSucc 201695207,.ofNat 187170816,.ofNat 812057992⟩),(106,none),
  (1,some ⟨.negSucc 206040619,.ofNat 187170816,.ofNat 810474938⟩),(106,none),
  (104,some ⟨.ofNat 234730,.ofNat 56754176,.ofNat 251189433⟩),(106,none),
  (1,some ⟨.ofNat 0,.ofNat 49545216,.ofNat 251658240⟩),(106,none),
  (78,some ⟨.negSucc 221960256,.negSucc 147849215,.ofNat 646536578⟩),(106,none),
  (88,some ⟨.negSucc 64978,.ofNat 31211520,.ofNat 253754385⟩),(106,none),
  (1,some ⟨.ofNat 0,.ofNat 31358976,.ofNat 251658240⟩),(106,none),
  (75,some ⟨.negSucc 514218,.ofNat 131792896,.ofNat 253691372⟩),(106,none),
  (1,some ⟨.ofNat 0,.ofNat 133038080,.ofNat 251658240⟩),(106,none),
  (104,some ⟨.negSucc 175103348,.ofNat 163577856,.ofNat 475633234⟩),(106,none),
  (64,some ⟨.negSucc 51,.negSucc 141090815,.ofNat 251657989⟩),(106,none),
  (1,some ⟨.ofNat 0,.negSucc 140820479,.ofNat 251658240⟩),(106,none),
  (5,some ⟨.negSucc 1080590,.ofNat 177995776,.ofNat 253455563⟩),(106,none),
  (1,some ⟨.ofNat 0,.ofNat 198180864,.ofNat 251658240⟩),(106,none),
  (96,some ⟨.ofNat 125596,.negSucc 86900735,.ofNat 253848788⟩),(106,none),
  (56,some ⟨.ofNat 778,.ofNat 60358656,.ofNat 251656346⟩),(106,none),
  (1,some ⟨.ofNat 0,.ofNat 54132736,.ofNat 251658240⟩),(106,none),
  (5,some ⟨.ofNat 129,.ofNat 196870144,.ofNat 251658019⟩),(106,none),
  (1,some ⟨.ofNat 0,.ofNat 200802304,.ofNat 251658240⟩),(106,none),
  (32,some ⟨.negSucc 88550712,.negSucc 161480703,.ofNat 358038040⟩),(106,none),
  (43,some ⟨.negSucc 783762650,.negSucc 17825791,.ofNat 1903905287⟩),(106,none),
  (59,some ⟨.ofNat 167903031,.ofNat 6291456,.ofNat 475085936⟩),(106,none),
  (18,some ⟨.ofNat 1275229,.negSucc 124366847,.ofNat 253323123⟩),(106,none),
  (1,some ⟨.ofNat 0,.negSucc 140730367,.ofNat 251658240⟩),(106,none),
  (58,some ⟨.negSucc 2482996,.ofNat 190840832,.ofNat 262922148⟩),(106,none),
  (1,none),(0,none),
  (74,some ⟨.negSucc 43806865,.ofNat 168034304,.ofNat 307251480⟩)]

theorem part32 : SpaceEq knot32 knot33 :=
  KT84.Fold.part_sound (l := steps32) (by decide +kernel)

#print axioms part32
end KT84.Unknot84
