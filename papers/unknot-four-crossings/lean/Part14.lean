import Fold
import Knots84

namespace KT84.Unknot84
open KT84.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def steps14 : List (Nat × Option V3) := [
  (41,none),(219,none),
  (191,none),(218,none),
  (183,none),(0,none),
  (132,none),(0,none),
  (158,none),(212,none),
  (133,some ⟨.ofNat 762034,.negSucc 48234495,.ofNat 272615911⟩),(212,none),
  (149,none),(210,none),
  (63,none),(208,none),
  (107,none),(206,none),
  (141,none),(0,none),
  (138,none),(0,none),
  (50,none),(200,none),
  (16,some ⟨.ofNat 1231349,.negSucc 103809023,.ofNat 253355834⟩),(200,none),
  (1,some ⟨.ofNat 0,.negSucc 106954751,.ofNat 251658240⟩),(200,none),
  (174,some ⟨.ofNat 530298730,.negSucc 20971519,.ofNat 2019320673⟩),(200,none),
  (1,some ⟨.ofNat 301125288,.negSucc 20971519,.ofNat 2072419284⟩),(200,none),
  (1,some ⟨.ofNat 3352951,.negSucc 20971519,.ofNat 343871990⟩),(200,none),
  (127,some ⟨.negSucc 152481,.negSucc 4194303,.ofNat 260045462⟩),(200,none),
  (199,none),(198,none),
  (98,none)]

theorem part14 : SpaceEq knot14 knot15 :=
  KT84.Fold.part_sound (l := steps14) (by decide +kernel)

#print axioms part14
end KT84.Unknot84
