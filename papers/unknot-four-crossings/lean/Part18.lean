import Fold
import Knots84

namespace KT84.Unknot84
open KT84.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def steps18 : List (Nat × Option V3) := [
  (1,some ⟨.ofNat 0,.negSucc 52428799,.ofNat 251658240⟩),(174,none),
  (123,some ⟨.negSucc 937081,.ofNat 19922944,.ofNat 253534386⟩),(174,none),
  (1,some ⟨.ofNat 0,.ofNat 10485760,.ofNat 251658240⟩),(174,none),
  (125,some ⟨.ofNat 159538,.ofNat 90177536,.ofNat 253749315⟩),(174,none),
  (1,some ⟨.ofNat 0,.ofNat 96468992,.ofNat 251658240⟩),(174,none),
  (112,some ⟨.ofNat 560009167,.negSucc 115343359,.ofNat 985041862⟩),(174,none),
  (173,some ⟨.negSucc 1293125,.negSucc 161480703,.ofNat 113252249⟩),(174,none),
  (162,some ⟨.ofNat 1243332,.negSucc 52428799,.ofNat 253347077⟩),(174,none),
  (1,some ⟨.ofNat 0,.negSucc 58720255,.ofNat 251658240⟩),(174,none),
  (127,some ⟨.negSucc 616064,.ofNat 56098816,.ofNat 253662862⟩),(174,none),
  (1,some ⟨.ofNat 0,.ofNat 61865984,.ofNat 251658240⟩),(174,none),
  (124,some ⟨.negSucc 94535650,.ofNat 23068672,.ofNat 466080094⟩),(174,none),
  (173,none),(0,none),
  (104,some ⟨.ofNat 26838525,.negSucc 20971519,.ofNat 339943639⟩),(172,none),
  (122,some ⟨.negSucc 937081,.ofNat 31457280,.ofNat 253534386⟩),(172,none),
  (1,some ⟨.ofNat 0,.ofNat 52428800,.ofNat 251658240⟩),(172,none),
  (32,some ⟨.ofNat 194642685,.negSucc 163577855,.ofNat 479540170⟩),(172,none),
  (1,some ⟨.ofNat 395871138,.negSucc 163577855,.ofNat 707813490⟩),(172,none),
  (1,some ⟨.ofNat 24965560,.negSucc 163577855,.ofNat 279972333⟩),(172,none),
  (122,some ⟨.negSucc 88657,.ofNat 212860928,.ofNat 253753517⟩),(172,none),
  (1,some ⟨.ofNat 0,.ofNat 216006656,.ofNat 251658240⟩),(172,none),
  (112,some ⟨.ofNat 17370100,.negSucc 197132287,.ofNat 269868082⟩),(172,none),
  (51,some ⟨.ofNat 1207359,.ofNat 142606336,.ofNat 259959507⟩),(172,none),
  (1,none)]

theorem part18 : SpaceEq knot18 knot19 :=
  KT84.Fold.part_sound (l := steps18) (by decide +kernel)

#print axioms part18
end KT84.Unknot84
