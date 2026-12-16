import Fold
import Knots84

namespace KT84.Unknot84
open KT84.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def steps16 : List (Nat × Option V3) := [
  (0,none),(69,none),
  (0,none),(41,some ⟨.negSucc 1027329,.ofNat 78643200,.ofNat 253486529⟩),
  (190,none),(1,some ⟨.ofNat 0,.ofNat 60817408,.ofNat 251658240⟩),
  (190,none),(78,some ⟨.negSucc 5642648,.negSucc 146800639,.ofNat 257865434⟩),
  (190,none),(1,none),
  (188,none),(132,some ⟨.negSucc 1309073,.ofNat 226492416,.ofNat 253296645⟩),
  (188,none),(1,some ⟨.ofNat 0,.ofNat 230686720,.ofNat 251658240⟩),
  (188,none),(68,some ⟨.negSucc 412781146,.negSucc 130023423,.ofNat 692570130⟩),
  (188,none),(69,some ⟨.negSucc 384077769,.ofNat 84934656,.ofNat 901636005⟩),
  (188,none),(1,some ⟨.negSucc 405310453,.ofNat 84934656,.ofNat 888612134⟩),
  (188,none),(71,some ⟨.ofNat 2992041,.negSucc 67108863,.ofNat 259495104⟩),
  (188,none),(134,none),
  (186,none),(54,none),
  (184,none),(126,some ⟨.negSucc 464633,.ofNat 72351744,.ofNat 253703273⟩),
  (184,none),(1,some ⟨.ofNat 0,.ofNat 69206016,.ofNat 251658240⟩),
  (184,none),(8,some ⟨.ofNat 823411,.ofNat 153092096,.ofNat 247845436⟩),
  (184,none),(1,some ⟨.ofNat 1024509,.ofNat 153092096,.ofNat 255421997⟩),
  (184,none),(150,some ⟨.negSucc 651900,.ofNat 168820736,.ofNat 253651497⟩),
  (184,none),(1,some ⟨.ofNat 0,.ofNat 165675008,.ofNat 251658240⟩),
  (184,none),(63,some ⟨.negSucc 217302,.ofNat 80740352,.ofNat 253744103⟩),
  (184,none),(1,some ⟨.ofNat 0,.ofNat 90177536,.ofNat 251658240⟩),
  (184,none),(85,some ⟨.ofNat 881328,.negSucc 198180863,.ofNat 253561213⟩)]

theorem part16 : SpaceEq knot16 knot17 :=
  KT84.Fold.part_sound (l := steps16) (by decide +kernel)

#print axioms part16
end KT84.Unknot84
