import Fold
import Knots84

namespace KT84.Unknot84
open KT84.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def steps29 : List (Nat × Option V3) := [
  (114,none),(1,some ⟨.ofNat 0,.negSucc 123469823,.ofNat 251658240⟩),
  (114,none),(76,some ⟨.ofNat 13947459,.negSucc 107216895,.ofNat 296186616⟩),
  (114,none),(113,none),
  (112,none),(90,some ⟨.negSucc 1109518,.ofNat 90832896,.ofNat 253437851⟩),
  (112,none),(1,some ⟨.ofNat 0,.ofNat 117702656,.ofNat 251658240⟩),
  (112,none),(14,some ⟨.negSucc 85369545,.ofNat 155189248,.ofNat 482835226⟩),
  (112,none),(97,some ⟨.negSucc 25553,.ofNat 131072000,.ofNat 251577241⟩),
  (112,none),(55,some ⟨.negSucc 106106728,.negSucc 184549375,.ofNat 483016015⟩),
  (112,none),(84,some ⟨.ofNat 199765,.negSucc 59768831,.ofNat 252142979⟩),
  (112,none),(1,some ⟨.ofNat 0,.negSucc 75497471,.ofNat 251658240⟩),
  (112,none),(27,some ⟨.ofNat 1938,.negSucc 11141119,.ofNat 251657578⟩),
  (112,none),(1,some ⟨.ofNat 0,.negSucc 10747903,.ofNat 251658240⟩),
  (112,none),(37,some ⟨.negSucc 944721,.ofNat 229113856,.ofNat 253530550⟩),
  (112,none),(1,some ⟨.ofNat 0,.ofNat 243269632,.ofNat 251658240⟩),
  (112,none),(33,some ⟨.negSucc 205985,.ofNat 149159936,.ofNat 253745251⟩),
  (112,none),(1,some ⟨.ofNat 0,.ofNat 130547712,.ofNat 251658240⟩),
  (112,none),(48,some ⟨.ofNat 117205497,.negSucc 184549375,.ofNat 477596128⟩),
  (112,none),(3,some ⟨.ofNat 49435274,.negSucc 160956415,.ofNat 177495411⟩),
  (112,none),(47,some ⟨.negSucc 10710705,.ofNat 69206016,.ofNat 487326124⟩),
  (112,none),(1,some ⟨.ofNat 57427447,.negSucc 33554431,.ofNat 1894822189⟩),
  (112,none),(1,some ⟨.ofNat 308448053,.negSucc 33554431,.ofNat 4350486765⟩),
  (112,none),(1,some ⟨.ofNat 2364148,.negSucc 33554431,.ofNat 272073900⟩),
  (112,none),(72,some ⟨.ofNat 1188343,.negSucc 107282431,.ofNat 253386212⟩),
  (112,none),(1,some ⟨.ofNat 0,.negSucc 127008767,.ofNat 251658240⟩),
  (112,none),(30,some ⟨.negSucc 937093356,.negSucc 5242879,.ofNat 2052472271⟩),
  (112,none),(83,some ⟨.ofNat 2353068546,.negSucc 75825151,.ofNat 4797061840⟩),
  (112,none),(1,some ⟨.ofNat 2342837868,.negSucc 75825151,.ofNat 4802343484⟩),
  (112,none),(40,some ⟨.negSucc 1064463,.ofNat 42598400,.ofNat 253465161⟩),
  (112,none),(1,some ⟨.ofNat 0,.ofNat 35913728,.ofNat 251658240⟩),
  (112,none),(107,some ⟨.ofNat 82278,.ofNat 58982400,.ofNat 252176032⟩),
  (112,none),(1,some ⟨.ofNat 0,.ofNat 63963136,.ofNat 251658240⟩),
  (112,none),(58,some ⟨.negSucc 120296408,.negSucc 163577855,.ofNat 470234286⟩),
  (112,none),(78,some ⟨.ofNat 277380,.ofNat 120455168,.ofNat 251213337⟩),
  (112,none),(1,some ⟨.ofNat 0,.ofNat 123207680,.ofNat 251658240⟩),
  (112,none),(1,some ⟨.negSucc 1109518,.ofNat 126746624,.ofNat 253437851⟩),
  (112,none),(1,some ⟨.ofNat 0,.ofNat 130285568,.ofNat 251658240⟩)]

theorem part29 : SpaceEq knot29 knot30 :=
  KT84.Fold.part_sound (l := steps29) (by decide +kernel)

#print axioms part29
end KT84.Unknot84
