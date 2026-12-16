import Fold
import Knots84

namespace KT84.Unknot84
open KT84.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def steps30 : List (Nat × Option V3) := [
  (112,none),(36,some ⟨.negSucc 55816427,.negSucc 163577855,.ofNat 494827400⟩),
  (112,none),(41,some ⟨.negSucc 605186569,.ofNat 50331648,.ofNat 1013649734⟩),
  (112,none),(67,some ⟨.ofNat 110798567,.negSucc 27262975,.ofNat 467169061⟩),
  (112,none),(30,some ⟨.ofNat 1186399,.negSucc 133103615,.ofNat 253387547⟩),
  (112,none),(1,some ⟨.ofNat 0,.negSucc 139198463,.ofNat 251658240⟩),
  (112,none),(29,some ⟨.negSucc 1065344,.ofNat 127139840,.ofNat 253464641⟩),
  (112,none),(1,some ⟨.ofNat 0,.ofNat 132644864,.ofNat 251658240⟩),
  (112,none),(42,some ⟨.ofNat 177512238,.negSucc 6029311,.ofNat 2421252264⟩),
  (112,none),(1,some ⟨.negSucc 484718733,.negSucc 6029311,.ofNat 2373849696⟩),
  (112,none),(94,some ⟨.negSucc 2096830,.ofNat 227803136,.ofNat 251621520⟩),
  (112,none),(1,some ⟨.ofNat 0,.ofNat 241172480,.ofNat 251658240⟩),
  (112,none),(1,some ⟨.ofNat 2096831,.ofNat 244318208,.ofNat 251694960⟩),
  (112,none),(1,some ⟨.ofNat 0,.ofNat 247463936,.ofNat 251658240⟩),
  (112,none),(103,some ⟨.ofNat 24105,.negSucc 133824511,.ofNat 251529404⟩),
  (112,none),(1,some ⟨.ofNat 0,.negSucc 131334143,.ofNat 251658240⟩),
  (112,none),(1,some ⟨.negSucc 96418,.negSucc 129171455,.ofNat 252173586⟩),
  (112,none),(1,some ⟨.ofNat 0,.negSucc 127008767,.ofNat 251658240⟩),
  (112,none),(27,some ⟨.negSucc 1056194,.ofNat 163315712,.ofNat 253470007⟩),
  (112,none),(1,some ⟨.ofNat 0,.ofNat 168820736,.ofNat 251658240⟩),
  (112,none),(1,some ⟨.ofNat 66012,.ofNat 180879360,.ofNat 251545005⟩),
  (112,none),(1,some ⟨.ofNat 0,.ofNat 192937984,.ofNat 251658240⟩),
  (112,none),(109,some ⟨.ofNat 12455,.ofNat 56885248,.ofNat 251627932⟩),
  (112,none),(1,some ⟨.ofNat 0,.ofNat 61341696,.ofNat 251658240⟩),
  (112,none),(1,some ⟨.negSucc 232738,.ofNat 63963136,.ofNat 252128038⟩),
  (112,none),(1,some ⟨.ofNat 0,.ofNat 66584576,.ofNat 251658240⟩),
  (112,none),(24,some ⟨.ofNat 1436404,.negSucc 62914559,.ofNat 301969387⟩),
  (112,none),(19,some ⟨.ofNat 159874657,.negSucc 150994943,.ofNat 464387454⟩),
  (112,none),(11,some ⟨.ofNat 428301,.negSucc 171311103,.ofNat 252136829⟩),
  (112,none),(96,some ⟨.ofNat 8155,.negSucc 99811327,.ofNat 251689977⟩),
  (112,none),(1,some ⟨.ofNat 0,.negSucc 119930879,.ofNat 251658240⟩),
  (112,none),(77,some ⟨.negSucc 137169,.ofNat 118030336,.ofNat 253750901⟩),
  (112,none),(1,some ⟨.ofNat 0,.ofNat 130154496,.ofNat 251658240⟩),
  (112,none),(93,some ⟨.negSucc 96418,.negSucc 129171455,.ofNat 252173586⟩),
  (112,none),(1,some ⟨.ofNat 0,.negSucc 131334143,.ofNat 251658240⟩),
  (112,none),(1,some ⟨.ofNat 24105,.negSucc 133496831,.ofNat 251529404⟩),
  (112,none),(1,some ⟨.ofNat 0,.negSucc 135659519,.ofNat 251658240⟩),
  (112,none)]

theorem part30 : SpaceEq knot30 knot31 :=
  KT84.Fold.part_sound (l := steps30) (by decide +kernel)

#print axioms part30
end KT84.Unknot84
