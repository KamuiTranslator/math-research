import Fold
import Knots84

namespace KT84.Unknot84
open KT84.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def steps15 : List (Nat × Option V3) := [
  (0,none),(12,some ⟨.negSucc 706675,.negSucc 112197631,.ofNat 253632742⟩),
  (196,none),(1,some ⟨.ofNat 0,.negSucc 119537663,.ofNat 251658240⟩),
  (196,none),(2,some ⟨.ofNat 7350740,.negSucc 90177535,.ofNat 482697169⟩),
  (196,none),(82,some ⟨.negSucc 143555,.ofNat 196083712,.ofNat 253750473⟩),
  (196,none),(1,some ⟨.ofNat 0,.ofNat 190840832,.ofNat 251658240⟩),
  (196,none),(128,some ⟨.ofNat 16740028,.negSucc 197132287,.ofNat 270448933⟩),
  (196,none),(195,none),
  (194,none),(91,some ⟨.negSucc 37961014,.ofNat 60817408,.ofNat 483660890⟩),
  (194,none),(154,some ⟨.negSucc 651146,.negSucc 84934655,.ofNat 253651743⟩),
  (194,none),(1,some ⟨.ofNat 0,.negSucc 136314879,.ofNat 251658240⟩),
  (194,none),(59,some ⟨.ofNat 1223690,.negSucc 147849215,.ofNat 253361363⟩),
  (194,none),(1,some ⟨.ofNat 0,.negSucc 140509183,.ofNat 251658240⟩),
  (194,none),(168,some ⟨.negSucc 169909849,.ofNat 163577856,.ofNat 479598196⟩),
  (194,none),(158,some ⟨.negSucc 918182,.ofNat 128974848,.ofNat 253543707⟩),
  (194,none),(1,some ⟨.ofNat 0,.ofNat 132120576,.ofNat 251658240⟩),
  (194,none),(124,some ⟨.ofNat 112158127,.negSucc 184549375,.ofNat 480143715⟩),
  (194,none),(135,some ⟨.ofNat 160300046,.negSucc 134217727,.ofNat 466706311⟩),
  (194,none),(88,some ⟨.ofNat 1436069,.negSucc 230686719,.ofNat 253186557⟩),
  (194,none),(1,some ⟨.ofNat 0,.negSucc 234881023,.ofNat 251658240⟩),
  (194,none),(36,some ⟨.negSucc 762033,.ofNat 44040192,.ofNat 272615911⟩),
  (194,none),(124,none)]

theorem part15 : SpaceEq knot15 knot16 :=
  KT84.Fold.part_sound (l := steps15) (by decide +kernel)

#print axioms part15
end KT84.Unknot84
