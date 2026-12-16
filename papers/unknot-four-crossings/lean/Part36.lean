import Fold
import Knots84

namespace KT84.Unknot84
open KT84.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def steps36 : List (Nat × Option V3) := [
  (92,none),(89,some ⟨.ofNat 940750,.negSucc 156237823,.ofNat 251583448⟩),
  (92,none),(22,some ⟨.ofNat 6637,.ofNat 109969408,.ofNat 251663042⟩),
  (92,none),(1,some ⟨.ofNat 0,.ofNat 230686720,.ofNat 251658240⟩),
  (92,none),(1,some ⟨.negSucc 6050,.ofNat 236978176,.ofNat 251652718⟩),
  (92,none),(1,some ⟨.ofNat 0,.ofNat 243269632,.ofNat 251658240⟩),
  (92,none),(86,some ⟨.ofNat 27718655,.negSucc 35651583,.ofNat 288540901⟩),
  (92,none),(41,some ⟨.negSucc 882664735,.negSucc 5242879,.ofNat 2079766032⟩),
  (92,none),(75,some ⟨.ofNat 511207,.negSucc 98041855,.ofNat 251537220⟩),
  (92,none),(16,some ⟨.ofNat 877,.ofNat 211288064,.ofNat 251656389⟩),
  (92,none),(1,some ⟨.ofNat 0,.ofNat 219152384,.ofNat 251658240⟩),
  (92,none),(80,some ⟨.ofNat 119907649,.negSucc 159383551,.ofNat 484650169⟩),
  (92,none),(62,some ⟨.negSucc 314892,.negSucc 144703487,.ofNat 251239050⟩),
  (92,none),(1,some ⟨.ofNat 0,.negSucc 145752063,.ofNat 251658240⟩),
  (92,none),(85,some ⟨.ofNat 114517,.negSucc 180092927,.ofNat 251722004⟩),
  (92,none),(1,some ⟨.ofNat 0,.negSucc 169345023,.ofNat 251658240⟩),
  (92,none),(64,some ⟨.negSucc 1498005,.ofNat 23068672,.ofNat 280980128⟩),
  (92,none),(1,none),
  (0,none),(8,some ⟨.negSucc 88216282,.ofNat 190447616,.ofNat 650974663⟩),
  (90,none),(38,some ⟨.ofNat 356566,.negSucc 126746111,.ofNat 252042608⟩),
  (90,none),(1,some ⟨.ofNat 0,.negSucc 112459775,.ofNat 251658240⟩),
  (90,none),(18,some ⟨.ofNat 159117607,.negSucc 39845887,.ofNat 472984774⟩),
  (90,none),(15,some ⟨.negSucc 11873446,.ofNat 86245376,.ofNat 305412776⟩),
  (90,none),(1,none),
  (0,none),(83,some ⟨.negSucc 280685,.ofNat 205225984,.ofNat 252101064⟩),
  (88,none),(1,some ⟨.ofNat 0,.ofNat 208338944,.ofNat 251658240⟩),
  (88,none),(23,some ⟨.negSucc 111533,.negSucc 23969791,.ofNat 252170527⟩),
  (88,none),(1,some ⟨.ofNat 0,.negSucc 79396863,.ofNat 251658240⟩),
  (88,none),(41,some ⟨.ofNat 356566,.negSucc 124385791,.ofNat 252042608⟩),
  (88,none),(1,some ⟨.ofNat 0,.negSucc 136311807,.ofNat 251658240⟩),
  (88,none),(17,some ⟨.ofNat 86879,.negSucc 110689535,.ofNat 253753592⟩),
  (88,none),(1,some ⟨.ofNat 0,.negSucc 133822975,.ofNat 251658240⟩),
  (88,none),(72,some ⟨.ofNat 52521606,.ofNat 50333184,.negSucc 117918399⟩),
  (88,none),(5,some ⟨.negSucc 185928195,.ofNat 50331648,.negSucc 86470386⟩),
  (88,none),(35,some ⟨.negSucc 111353446,.ofNat 138690560,.ofNat 381971689⟩),
  (88,none),(17,some ⟨.negSucc 132126310,.ofNat 153845760,.ofNat 407106539⟩),
  (88,none),(11,some ⟨.negSucc 183930576,.ofNat 60325888,.ofNat 469210536⟩),
  (88,none),(13,some ⟨.negSucc 69953879,.negSucc 148766719,.ofNat 337018438⟩),
  (88,none),(41,some ⟨.negSucc 211252827,.ofNat 38502400,.ofNat 517647054⟩),
  (88,none),(7,some ⟨.negSucc 63519954,.ofNat 167837696,.ofNat 332268439⟩),
  (88,none),(25,some ⟨.negSucc 92353829,.ofNat 138936320,.ofNat 369788183⟩),
  (88,none),(73,some ⟨.negSucc 79962781,.ofNat 108920832,.ofNat 373830669⟩),
  (88,none),(9,some ⟨.negSucc 115843370,.ofNat 27410432,.ofNat 431133885⟩),
  (88,none),(69,some ⟨.negSucc 100452980,.negSucc 36306943,.ofNat 412996002⟩),
  (88,none),(75,some ⟨.negSucc 36215012,.negSucc 169016575,.ofNat 312014107⟩),
  (88,none),(47,some ⟨.negSucc 70081384,.negSucc 13991935,.ofNat 368502081⟩),
  (88,none)]

theorem part36 : SpaceEq knot36 knot37 :=
  KT84.Fold.part_sound (l := steps36) (by decide +kernel)

#print axioms part36
end KT84.Unknot84
