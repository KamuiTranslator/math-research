import Fold
import Knots84

namespace KT84.Unknot84
open KT84.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def steps33 : List (Nat × Option V3) := [
  (104,none),(89,some ⟨.ofNat 157425930,.negSucc 159383551,.ofNat 461134157⟩),
  (104,none),(77,some ⟨.negSucc 2125517,.ofNat 10174464,.ofNat 255323416⟩),
  (104,none),(1,none),
  (102,none),(13,some ⟨.negSucc 916045,.negSucc 70516735,.ofNat 251606535⟩),
  (102,none),(1,some ⟨.ofNat 129092,.negSucc 70516735,.ofNat 250749863⟩),
  (102,none),(101,none),
  (0,none),(8,some ⟨.ofNat 487364,.negSucc 86900735,.ofNat 253797574⟩),
  (100,none),(3,some ⟨.ofNat 163765934,.negSucc 39845887,.ofNat 469567777⟩),
  (100,none),(7,some ⟨.negSucc 114914523,.negSucc 8019967,.ofNat 770281676⟩),
  (100,none),(75,some ⟨.ofNat 637346,.negSucc 44433407,.ofNat 247173453⟩),
  (100,none),(29,some ⟨.negSucc 5571222,.ofNat 157286400,.ofNat 262940578⟩),
  (100,none),(53,some ⟨.ofNat 372929161,.negSucc 152043519,.ofNat 747907254⟩),
  (100,none),(23,some ⟨.ofNat 113425190,.negSucc 111149055,.ofNat 472125551⟩),
  (100,none),(77,some ⟨.negSucc 469762185,.negSucc 6029311,.ofNat 2377210477⟩),
  (100,none),(31,some ⟨.negSucc 117797857,.negSucc 184549375,.ofNat 477287853⟩),
  (100,none),(89,some ⟨.negSucc 119315852,.negSucc 163577855,.ofNat 470771090⟩),
  (100,none),(81,some ⟨.negSucc 107369041,.ofNat 155189248,.ofNat 473474938⟩),
  (100,none),(91,some ⟨.negSucc 138855861,.ofNat 104857600,.ofNat 486227839⟩),
  (100,none),(84,some ⟨.negSucc 943015,.ofNat 165937152,.ofNat 253531410⟩),
  (100,none),(1,some ⟨.ofNat 0,.ofNat 181927936,.ofNat 251658240⟩),
  (100,none),(25,some ⟨.negSucc 1241348,.ofNat 10321920,.ofNat 253348536⟩),
  (100,none),(1,some ⟨.ofNat 0,.negSucc 10616831,.ofNat 251658240⟩),
  (100,none),(44,some ⟨.negSucc 235102129,.negSucc 147849215,.ofNat 638856182⟩),
  (100,none),(38,some ⟨.negSucc 9841,.negSucc 140707839,.ofNat 251689495⟩),
  (100,none),(1,some ⟨.ofNat 0,.negSucc 140775423,.ofNat 251658240⟩),
  (100,none),(0,some ⟨.negSucc 15097304,.ofNat 23068672,.ofNat 276839354⟩),
  (100,none),(29,some ⟨.ofNat 284062740,.negSucc 152043519,.ofNat 803607153⟩),
  (100,none),(88,some ⟨.negSucc 1182435,.ofNat 132055040,.ofNat 253390259⟩),
  (100,none),(1,some ⟨.ofNat 0,.ofNat 133824512,.ofNat 251658240⟩),
  (100,none),(58,some ⟨.ofNat 119926074,.negSucc 159383551,.ofNat 484640686⟩),
  (100,none),(2,some ⟨.negSucc 1050,.negSucc 141311999,.ofNat 251650116⟩),
  (100,none),(1,some ⟨.ofNat 0,.negSucc 141803519,.ofNat 251658240⟩),
  (100,none),(93,some ⟨.negSucc 5247,.negSucc 127598591,.ofNat 251690585⟩),
  (100,none),(1,some ⟨.ofNat 0,.negSucc 131727359,.ofNat 251658240⟩),
  (100,none),(1,some ⟨.ofNat 1312,.negSucc 134076415,.ofNat 251650154⟩),
  (100,none),(1,some ⟨.ofNat 0,.negSucc 136425471,.ofNat 251658240⟩),
  (100,none),(1,some ⟨.negSucc 2535,.negSucc 138589183,.ofNat 251666029⟩),
  (100,none),(1,some ⟨.ofNat 0,.negSucc 140752895,.ofNat 251658240⟩),
  (100,none),(1,some ⟨.ofNat 41,.negSucc 140820479,.ofNat 251657987⟩),
  (100,none),(1,some ⟨.ofNat 0,.negSucc 140888063,.ofNat 251658240⟩),
  (100,none)]

theorem part33 : SpaceEq knot33 knot34 :=
  KT84.Fold.part_sound (l := steps33) (by decide +kernel)

#print axioms part33
end KT84.Unknot84
