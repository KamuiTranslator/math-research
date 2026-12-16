import Fold
import Knots84

namespace KT84.Unknot84
open KT84.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def steps17 : List (Nat × Option V3) := [
  (184,none),(1,some ⟨.ofNat 0,.negSucc 203423743,.ofNat 251658240⟩),
  (184,none),(57,some ⟨.negSucc 949160,.ofNat 128974848,.ofNat 253528304⟩),
  (184,none),(1,some ⟨.ofNat 0,.ofNat 125829120,.ofNat 251658240⟩),
  (184,none),(141,some ⟨.ofNat 1344240,.ofNat 63963136,.ofNat 253267919⟩),
  (184,none),(1,some ⟨.ofNat 0,.ofNat 111149056,.ofNat 251658240⟩),
  (184,none),(70,some ⟨.negSucc 1393333,.ofNat 200278016,.ofNat 256166425⟩),
  (184,none),(183,none),
  (0,none),(14,some ⟨.negSucc 5218017,.ofNat 176160768,.ofNat 267603373⟩),
  (182,none),(181,none),
  (0,none),(88,some ⟨.ofNat 169753403,.negSucc 205520895,.ofNat 446176473⟩),
  (180,none),(179,none),
  (178,none),(90,some ⟨.negSucc 1184826,.ofNat 101187584,.ofNat 253388625⟩),
  (178,none),(1,some ⟨.ofNat 0,.ofNat 89128960,.ofNat 251658240⟩),
  (178,none),(70,some ⟨.ofNat 115632688,.negSucc 111149055,.ofNat 470975796⟩),
  (178,none),(100,some ⟨.negSucc 715533,.ofNat 162004992,.ofNat 253629549⟩),
  (178,none),(1,some ⟨.ofNat 0,.ofNat 164626432,.ofNat 251658240⟩),
  (178,none),(96,some ⟨.ofNat 432251014,.negSucc 55574527,.ofNat 950929632⟩),
  (178,none),(143,some ⟨.ofNat 123255266,.negSucc 27262975,.ofNat 460295187⟩),
  (178,none),(177,none),
  (176,none),(65,some ⟨.negSucc 5032171,.ofNat 157286400,.ofNat 263191102⟩),
  (176,none),(175,none),
  (174,none),(130,some ⟨.ofNat 393041,.negSucc 59768831,.ofNat 253718232⟩),
  (174,none)]

theorem part17 : SpaceEq knot17 knot18 :=
  KT84.Fold.part_sound (l := steps17) (by decide +kernel)

#print axioms part17
end KT84.Unknot84
