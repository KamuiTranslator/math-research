import Fold
import Knots84

namespace KT84.Unknot84
open KT84.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def steps21 : List (Nat × Option V3) := [
  (1,some ⟨.ofNat 0,.ofNat 31457280,.ofNat 251658240⟩),(152,none),
  (83,some ⟨.ofNat 983685,.negSucc 158334975,.ofNat 253510377⟩),(152,none),
  (1,some ⟨.ofNat 0,.negSucc 153092095,.ofNat 251658240⟩),(152,none),
  (112,some ⟨.ofNat 172056723,.negSucc 44040191,.ofNat 481076321⟩),(152,none),
  (121,some ⟨.negSucc 3696435,.negSucc 4194303,.ofNat 259188519⟩),(152,none),
  (1,none),(150,none),
  (12,some ⟨.negSucc 240200,.ofNat 77594624,.ofNat 253741591⟩),(150,none),
  (1,some ⟨.ofNat 0,.ofNat 65011712,.ofNat 251658240⟩),(150,none),
  (59,some ⟨.ofNat 1160030,.negSucc 134742015,.ofNat 253405345⟩),(150,none),
  (1,some ⟨.ofNat 0,.negSucc 131071999,.ofNat 251658240⟩),(150,none),
  (84,some ⟨.negSucc 124525003,.ofNat 104857600,.ofNat 494139932⟩),(150,none),
  (149,none),(148,none),
  (9,some ⟨.negSucc 1496861,.ofNat 82837504,.ofNat 260444543⟩),(148,none),
  (1,none),(146,none),
  (51,some ⟨.ofNat 91138494,.negSucc 111149055,.ofNat 482233355⟩),(146,none),
  (90,some ⟨.negSucc 1109518,.ofNat 74973184,.ofNat 253437851⟩),(146,none),
  (1,some ⟨.ofNat 0,.ofNat 60817408,.ofNat 251658240⟩),(146,none),
  (125,some ⟨.negSucc 1052845,.ofNat 43515904,.ofNat 253471955⟩),(146,none),
  (1,some ⟨.ofNat 0,.ofNat 49283072,.ofNat 251658240⟩),(146,none),
  (98,some ⟨.ofNat 193007649,.negSucc 109051903,.ofNat 473978552⟩),(146,none),
  (1,none),(0,none),
  (4,some ⟨.negSucc 303030876,.negSucc 147849215,.ofNat 588359214⟩),(144,none),
  (1,some ⟨.negSucc 212689398,.negSucc 147849215,.ofNat 651606334⟩),(144,none),
  (42,some ⟨.negSucc 949160,.ofNat 128974848,.ofNat 253528304⟩),(144,none),
  (1,some ⟨.ofNat 0,.ofNat 132120576,.ofNat 251658240⟩),(144,none),
  (61,some ⟨.negSucc 1230161,.negSucc 104333311,.ofNat 249959785⟩),(144,none),
  (1,some ⟨.ofNat 0,.negSucc 99614719,.ofNat 251658240⟩),(144,none),
  (83,some ⟨.negSucc 650146,.ofNat 153354240,.ofNat 253652069⟩)]

theorem part21 : SpaceEq knot21 knot22 :=
  KT84.Fold.part_sound (l := steps21) (by decide +kernel)

#print axioms part21
end KT84.Unknot84
