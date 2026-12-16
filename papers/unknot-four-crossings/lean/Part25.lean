import Fold
import Knots84

namespace KT84.Unknot84
open KT84.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def steps25 : List (Nat × Option V3) := [
  (136,none),(1,some ⟨.ofNat 0,.negSucc 116391935,.ofNat 251658240⟩),
  (136,none),(8,some ⟨.negSucc 61939777,.negSucc 180355071,.ofNat 495011969⟩),
  (136,none),(81,some ⟨.ofNat 286000967,.negSucc 152043519,.ofNat 802605325⟩),
  (136,none),(70,some ⟨.negSucc 644729,.ofNat 117440512,.ofNat 253653827⟩),
  (136,none),(1,some ⟨.ofNat 0,.ofNat 125829120,.ofNat 251658240⟩),
  (136,none),(84,some ⟨.ofNat 123940742,.negSucc 27262975,.ofNat 459888711⟩),
  (136,none),(39,some ⟨.ofNat 195399852,.negSucc 109051903,.ofNat 471878974⟩),
  (136,none),(62,some ⟨.negSucc 5251,.ofNat 227540992,.ofNat 251664527⟩),
  (136,none),(1,some ⟨.ofNat 0,.ofNat 239075328,.ofNat 251658240⟩),
  (136,none),(34,some ⟨.negSucc 61307616,.negSucc 167772159,.ofNat 496903147⟩),
  (136,none),(115,some ⟨.negSucc 78339899,.ofNat 79167488,.ofNat 672243503⟩),
  (136,none),(1,some ⟨.negSucc 91190059,.ofNat 79167488,.ofNat 669645652⟩),
  (136,none),(97,some ⟨.negSucc 113703430,.ofNat 113246208,.ofNat 496967666⟩),
  (136,none),(126,none),
  (0,none),(9,none),
  (0,none),(14,none),
  (130,none),(83,some ⟨.ofNat 12744297,.negSucc 60293119,.ofNat 700267782⟩),
  (130,none),(43,some ⟨.negSucc 9179617,.ofNat 148111360,.ofNat 282294090⟩),
  (130,none),(129,none),
  (128,none),(14,none),
  (0,none),(15,some ⟨.negSucc 11650130,.ofNat 41549824,.ofNat 270034391⟩),
  (126,none),(82,some ⟨.negSucc 1206594,.negSucc 83099647,.ofNat 253373517⟩),
  (126,none),(1,some ⟨.ofNat 0,.negSucc 196083711,.ofNat 251658240⟩),
  (126,none),(19,some ⟨.ofNat 13819,.ofNat 141033472,.ofNat 251628528⟩),
  (126,none),(1,some ⟨.ofNat 0,.ofNat 149946368,.ofNat 251658240⟩),
  (126,none),(104,some ⟨.negSucc 1230024585,.negSucc 7864319,.ofNat 5456015737⟩),
  (126,none),(118,some ⟨.negSucc 173680,.negSucc 125566975,.ofNat 252152925⟩),
  (126,none),(1,some ⟨.ofNat 0,.negSucc 131596287,.ofNat 251658240⟩),
  (126,none),(49,some ⟨.ofNat 1164670,.ofNat 48496640,.ofNat 249914225⟩),
  (126,none),(1,some ⟨.ofNat 0,.ofNat 50855936,.ofNat 251658240⟩),
  (126,none),(3,some ⟨.negSucc 1109518,.ofNat 83361792,.ofNat 253437851⟩)]

theorem part25 : SpaceEq knot25 knot26 :=
  KT84.Fold.part_sound (l := steps25) (by decide +kernel)

#print axioms part25
end KT84.Unknot84
