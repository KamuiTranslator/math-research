import Fold
import Knots84

namespace KT84.Unknot84
open KT84.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def steps20 : List (Nat × Option V3) := [
  (12,some ⟨.negSucc 13693139,.ofNat 23068672,.ofNat 277629667⟩),(160,none),
  (1,none),(0,none),
  (80,some ⟨.ofNat 147733589,.ofNat 6291456,.ofNat 488905263⟩),(158,none),
  (135,some ⟨.ofNat 87854366,.negSucc 83886079,.ofNat 481902391⟩),(158,none),
  (66,some ⟨.ofNat 330058,.negSucc 180355071,.ofNat 252065597⟩),(158,none),
  (1,some ⟨.ofNat 0,.negSucc 176160767,.ofNat 251658240⟩),(158,none),
  (1,some ⟨.negSucc 1230533,.negSucc 173015039,.ofNat 249960055⟩),(158,none),
  (1,some ⟨.ofNat 0,.negSucc 169869311,.ofNat 251658240⟩),(158,none),
  (1,some ⟨.ofNat 307634,.negSucc 167772159,.ofNat 252082786⟩),(158,none),
  (1,some ⟨.ofNat 0,.negSucc 165675007,.ofNat 251658240⟩),(158,none),
  (15,some ⟨.negSucc 299937,.ofNat 99614720,.ofNat 253733832⟩),(158,none),
  (1,some ⟨.ofNat 0,.ofNat 106954752,.ofNat 251658240⟩),(158,none),
  (14,some ⟨.negSucc 66449383,.negSucc 17825791,.ofNat 2079167112⟩),(158,none),
  (1,some ⟨.ofNat 132636380,.negSucc 17825791,.ofNat 2075558399⟩),(158,none),
  (120,some ⟨.negSucc 343448,.negSucc 171966463,.ofNat 253727078⟩),(158,none),
  (1,some ⟨.ofNat 0,.negSucc 176160767,.ofNat 251658240⟩),(158,none),
  (68,some ⟨.ofNat 150586498,.ofNat 131072000,.ofNat 914238829⟩),(158,none),
  (1,some ⟨.ofNat 112634176,.ofNat 131072000,.ofNat 921735006⟩),(158,none),
  (19,some ⟨.negSucc 1728085,.ofNat 57147392,.ofNat 260935856⟩),(158,none),
  (157,none),(156,none),
  (81,none),(0,none),
  (18,some ⟨.ofNat 902173,.ofNat 112197632,.ofNat 262105117⟩),(154,none),
  (1,none),(0,none),
  (135,some ⟨.ofNat 1287483,.ofNat 50331648,.ofNat 253313666⟩),(152,none),
  (1,some ⟨.ofNat 0,.negSucc 10485759,.ofNat 251658240⟩),(152,none),
  (49,some ⟨.ofNat 321073,.ofNat 59768832,.ofNat 249585812⟩),(152,none)]

theorem part20 : SpaceEq knot20 knot21 :=
  KT84.Fold.part_sound (l := steps20) (by decide +kernel)

#print axioms part20
end KT84.Unknot84
