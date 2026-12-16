import Fold
import Knots84

namespace KT84.Unknot84
open KT84.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def steps41 : List (Nat × Option V3) := [
  (1,some ⟨.ofNat 0,.ofNat 232652800,.ofNat 251658240⟩),(88,none),
  (77,some ⟨.negSucc 872116,.negSucc 95993343,.ofNat 253565452⟩),(88,none),
  (1,some ⟨.ofNat 0,.negSucc 146096127,.ofNat 251658240⟩),(88,none),
  (1,some ⟨.ofNat 254514,.negSucc 146178047,.ofNat 251199873⟩),(88,none),
  (1,some ⟨.ofNat 0,.negSucc 146259967,.ofNat 251658240⟩),(88,none),
  (27,some ⟨.ofNat 2067962,.ofNat 46990848,.ofNat 251309559⟩),(88,none),
  (1,some ⟨.ofNat 0,.ofNat 230293504,.ofNat 251658240⟩),(88,none),
  (2,some ⟨.ofNat 25872379457,.ofNat 41811968,.ofNat 50529844647⟩),(88,none),
  (1,some ⟨.negSucc 53529659789,.ofNat 41811968,.ofNat 18468451863⟩),(88,none),
  (1,some ⟨.negSucc 2033409,.ofNat 41811968,.ofNat 240533660⟩),(88,none),
  (87,none),(0,none),
  (0,none),(84,none),
  (0,none),(82,none),
  (0,none),(0,none),
  (79,none),(78,none),
  (0,none),(76,none),
  (0,none),(0,none),
  (73,none),(0,none),
  (71,none),(70,none),
  (0,none),(0,none),
  (67,none),(66,none),
  (0,none),(64,none),
  (0,none),(62,none),
  (7,none),(0,none),
  (53,none),(0,none),
  (57,none),(56,none),
  (1,none),(0,none),
  (52,none),(52,none),
  (50,none),(0,none),
  (0,none),(0,none),
  (0,some ⟨.negSucc 24207475,.negSucc 155317247,.ofNat 361238448⟩),(48,none),
  (47,none),(0,none),
  (2,some ⟨.negSucc 2546165081,.negSucc 14745599,.ofNat 5528396645⟩),(46,none),
  (1,some ⟨.negSucc 1263837597,.negSucc 14745599,.ofNat 5972640616⟩),(46,none),
  (45,none),(44,none),
  (0,none),(42,none),
  (0,none),(40,none),
  (20,none),(0,none),
  (18,none),(36,none),
  (0,none),(0,none),
  (33,none),(0,none),
  (11,none),(30,none),
  (19,none),(28,none),
  (0,none),(26,none),
  (0,none),(24,none),
  (20,none),(0,none),
  (2,none),(0,none),
  (19,none),(18,none),
  (0,none),(0,none),
  (0,none),(14,none),
  (0,none),(12,none),
  (6,none),(10,none),
  (9,none),(0,none),
  (0,none),(0,none),
  (4,none),(4,none),
  (0,none)]

theorem part41 : SpaceEq knot41 knot42 :=
  KT84.Fold.part_sound (l := steps41) (by decide +kernel)

#print axioms part41
end KT84.Unknot84
