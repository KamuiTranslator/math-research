import Fold
import Knots84

namespace KT84.Unknot84
open KT84.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def steps22 : List (Nat × Option V3) := [
  (144,none),(1,some ⟨.ofNat 0,.ofNat 164102144,.ofNat 251658240⟩),
  (144,none),(15,some ⟨.ofNat 106778,.ofNat 226492416,.ofNat 252171540⟩),
  (144,none),(1,some ⟨.ofNat 0,.ofNat 234881024,.ofNat 251658240⟩),
  (144,none),(23,some ⟨.negSucc 1179083,.negSucc 6291455,.ofNat 253392543⟩),
  (144,none),(1,some ⟨.ofNat 0,.ofNat 8388608,.ofNat 251658240⟩),
  (144,none),(1,some ⟨.ofNat 1179084,.ofNat 15728640,.ofNat 249923937⟩),
  (144,none),(1,some ⟨.ofNat 0,.ofNat 23068672,.ofNat 251658240⟩),
  (144,none),(1,some ⟨.negSucc 1179083,.ofNat 25690112,.ofNat 253392543⟩),
  (144,none),(1,some ⟨.ofNat 0,.ofNat 28311552,.ofNat 251658240⟩),
  (144,none),(135,some ⟨.negSucc 1109518,.ofNat 81788928,.ofNat 253437851⟩),
  (144,none),(1,some ⟨.ofNat 0,.ofNat 102760448,.ofNat 251658240⟩),
  (144,none),(139,some ⟨.negSucc 715533,.ofNat 165675008,.ofNat 253629549⟩),
  (144,none),(1,some ⟨.ofNat 0,.ofNat 166723584,.ofNat 251658240⟩),
  (144,none),(13,some ⟨.negSucc 50982,.ofNat 103284736,.ofNat 253754772⟩),
  (144,none),(1,some ⟨.ofNat 0,.ofNat 105906176,.ofNat 251658240⟩),
  (144,none),(91,some ⟨.negSucc 1174861,.ofNat 25427968,.ofNat 253395406⟩),
  (144,none),(1,some ⟨.ofNat 0,.ofNat 29884416,.ofNat 251658240⟩),
  (144,none),(70,some ⟨.ofNat 630337,.negSucc 156237823,.ofNat 252360579⟩),
  (144,none),(1,none),
  (0,none),(110,some ⟨.ofNat 213714698,.ofNat 133169152,.ofNat 1036785963⟩),
  (142,none),(1,some ⟨.ofNat 126006071,.ofNat 133169152,.ofNat 1055537574⟩),
  (142,none),(141,none),
  (0,none),(52,some ⟨.negSucc 116752177,.negSucc 163577855,.ofNat 472147793⟩),
  (140,none),(130,some ⟨.negSucc 306435,.negSucc 165150719,.ofNat 253732883⟩),
  (140,none),(1,some ⟨.ofNat 0,.negSucc 170917887,.ofNat 251658240⟩),
  (140,none),(1,some ⟨.ofNat 76609,.negSucc 174587903,.ofNat 251139579⟩),
  (140,none),(1,some ⟨.ofNat 0,.negSucc 178257919,.ofNat 251658240⟩),
  (140,none),(133,some ⟨.ofNat 1359090,.ofNat 104857600,.ofNat 253255400⟩),
  (140,none)]

theorem part22 : SpaceEq knot22 knot23 :=
  KT84.Fold.part_sound (l := steps22) (by decide +kernel)

#print axioms part22
end KT84.Unknot84
