import Fold
import Knots84

namespace KT84.Unknot84
open KT84.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def steps02 : List (Nat × Option V3) := [
  (225,some ⟨.ofNat 0,.negSucc 33554431,.ofNat 251658240⟩),(284,some ⟨.ofNat 0,.negSucc 29360127,.ofNat 251658240⟩),
  (206,some ⟨.ofNat 0,.negSucc 25165823,.ofNat 251658240⟩),(349,some ⟨.ofNat 0,.negSucc 20971519,.ofNat 251658240⟩),
  (72,some ⟨.ofNat 0,.negSucc 16777215,.ofNat 251658240⟩),(36,some ⟨.ofNat 0,.negSucc 12582911,.ofNat 251658240⟩),
  (245,some ⟨.ofNat 0,.negSucc 8388607,.ofNat 251658240⟩),(198,some ⟨.ofNat 0,.negSucc 4194303,.ofNat 251658240⟩),
  (180,some ⟨.ofNat 0,.ofNat 0,.ofNat 251658240⟩),(213,some ⟨.ofNat 0,.ofNat 4194304,.ofNat 251658240⟩),
  (128,some ⟨.ofNat 0,.ofNat 8388608,.ofNat 251658240⟩),(361,some ⟨.ofNat 0,.ofNat 12582912,.ofNat 251658240⟩),
  (328,some ⟨.ofNat 0,.ofNat 16777216,.ofNat 251658240⟩),(32,some ⟨.ofNat 0,.ofNat 20971520,.ofNat 251658240⟩),
  (257,some ⟨.ofNat 0,.ofNat 25165824,.ofNat 251658240⟩),(277,some ⟨.ofNat 0,.ofNat 29360128,.ofNat 251658240⟩),
  (286,some ⟨.ofNat 0,.ofNat 33554432,.ofNat 251658240⟩),(22,some ⟨.ofNat 0,.ofNat 37748736,.ofNat 251658240⟩),
  (263,some ⟨.ofNat 0,.ofNat 41943040,.ofNat 251658240⟩),(181,some ⟨.ofNat 0,.ofNat 46137344,.ofNat 251658240⟩),
  (37,some ⟨.ofNat 0,.ofNat 50331648,.ofNat 251658240⟩)]

theorem part02 : SpaceEq knot02 knot03 :=
  KT84.Fold.part_sound (l := steps02) (by decide +kernel)

#print axioms part02
end KT84.Unknot84
