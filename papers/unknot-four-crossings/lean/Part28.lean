import Fold
import Knots84

namespace KT84.Unknot84
open KT84.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def steps28 : List (Nat × Option V3) := [
  (118,none),(97,some ⟨.ofNat 783851,.negSucc 66060287,.ofNat 278909945⟩),
  (118,none),(117,none),
  (0,none),(83,some ⟨.negSucc 298658,.ofNat 30965760,.ofNat 252089147⟩),
  (116,none),(1,some ⟨.ofNat 0,.ofNat 31260672,.ofNat 251658240⟩),
  (116,none),(41,some ⟨.ofNat 7752,.negSucc 49283071,.ofNat 251655591⟩),
  (116,none),(1,some ⟨.ofNat 0,.negSucc 11534335,.ofNat 251658240⟩),
  (116,none),(70,some ⟨.negSucc 3194792,.ofNat 190840832,.ofNat 262741299⟩),
  (116,none),(89,some ⟨.negSucc 93919980,.ofNat 113246208,.ofNat 505201574⟩),
  (116,none),(66,some ⟨.ofNat 1185457,.negSucc 11796479,.ofNat 253388193⟩),
  (116,none),(1,some ⟨.ofNat 0,.negSucc 11010047,.ofNat 251658240⟩),
  (116,none),(114,some ⟨.negSucc 108201180,.negSucc 163577855,.ofNat 476467533⟩),
  (116,none),(27,some ⟨.ofNat 5543721,.negSucc 191365119,.ofNat 262367001⟩),
  (116,none),(14,some ⟨.negSucc 663193,.ofNat 126877696,.ofNat 253647768⟩),
  (116,none),(1,some ⟨.ofNat 0,.ofNat 124780544,.ofNat 251658240⟩),
  (116,none),(69,some ⟨.negSucc 17015,.negSucc 202637311,.ofNat 249561157⟩),
  (116,none),(1,some ⟨.ofNat 0,.negSucc 203948031,.ofNat 251658240⟩),
  (116,none),(34,some ⟨.ofNat 195712020,.negSucc 109051903,.ofNat 471601594⟩),
  (116,none),(114,some ⟨.ofNat 24236,.negSucc 14417919,.ofNat 251787052⟩),
  (116,none),(1,some ⟨.ofNat 0,.negSucc 24641535,.ofNat 251658240⟩),
  (116,none),(22,some ⟨.negSucc 603637207,.ofNat 50331648,.ofNat 1014877699⟩),
  (116,none),(1,some ⟨.negSucc 550941185,.ofNat 50331648,.negSucc 550430053⟩),
  (116,none),(6,some ⟨.negSucc 143889,.ofNat 120848384,.ofNat 253750450⟩),
  (116,none),(1,some ⟨.ofNat 0,.ofNat 113770496,.ofNat 251658240⟩),
  (116,none),(96,some ⟨.negSucc 5814229,.negSucc 191365119,.ofNat 262222574⟩),
  (116,none),(1,none),
  (114,none),(73,some ⟨.ofNat 313994076,.ofNat 85983232,.ofNat 757757597⟩),
  (114,none),(49,some ⟨.ofNat 511871,.negSucc 98041855,.ofNat 251776419⟩),
  (114,none),(68,some ⟨.ofNat 930855,.negSucc 53477375,.ofNat 253537483⟩),
  (114,none),(1,some ⟨.ofNat 0,.negSucc 44040191,.ofNat 251658240⟩),
  (114,none),(38,some ⟨.ofNat 377937155,.negSucc 55574527,.ofNat 981716406⟩),
  (114,none),(61,some ⟨.ofNat 19528105,.ofNat 134217728,.ofNat 483893126⟩),
  (114,none),(68,some ⟨.negSucc 51,.negSucc 141950975,.ofNat 251657989⟩),
  (114,none),(1,some ⟨.ofNat 0,.negSucc 142344191,.ofNat 251658240⟩),
  (114,none),(64,some ⟨.ofNat 274109016,.ofNat 85983232,.ofNat 780423866⟩),
  (114,none),(44,some ⟨.negSucc 31932,.negSucc 127533055,.ofNat 251785362⟩)]

theorem part28 : SpaceEq knot28 knot29 :=
  KT84.Fold.part_sound (l := steps28) (by decide +kernel)

#print axioms part28
end KT84.Unknot84
