import Fold
import Knots84

namespace KT84.Unknot84
open KT84.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def steps31 : List (Nat × Option V3) := [
  (1,some ⟨.negSucc 9841,.negSucc 138149887,.ofNat 251689495⟩),(112,none),
  (1,some ⟨.ofNat 0,.negSucc 140640255,.ofNat 251658240⟩),(112,none),
  (20,some ⟨.negSucc 21689033,.ofNat 134217728,.ofNat 483701286⟩),(112,none),
  (1,none),(110,none),
  (86,some ⟨.negSucc 50901,.ofNat 231735296,.ofNat 253754774⟩),(110,none),
  (1,some ⟨.ofNat 0,.ofNat 224395264,.ofNat 251658240⟩),(110,none),
  (40,some ⟨.ofNat 745841331,.ofNat 79691776,.ofNat 1244169037⟩),(110,none),
  (54,some ⟨.negSucc 1080590,.ofNat 164888576,.ofNat 253455563⟩),(110,none),
  (1,some ⟨.ofNat 0,.ofNat 157810688,.ofNat 251658240⟩),(110,none),
  (57,some ⟨.ofNat 339887,.ofNat 243269632,.ofNat 252057432⟩),(110,none),
  (1,some ⟨.ofNat 0,.ofNat 251658240,.ofNat 251658240⟩),(110,none),
  (20,some ⟨.ofNat 128312949,.ofNat 6291456,.ofNat 499946682⟩),(110,none),
  (107,some ⟨.negSucc 115764894,.negSucc 163577855,.ofNat 472667749⟩),(110,none),
  (36,some ⟨.negSucc 51,.negSucc 141852671,.ofNat 251657989⟩),(110,none),
  (1,some ⟨.ofNat 0,.negSucc 141361151,.ofNat 251658240⟩),(110,none),
  (22,some ⟨.ofNat 18464,.ofNat 144179200,.ofNat 251580178⟩),(110,none),
  (1,some ⟨.negSucc 52110,.ofNat 144179200,.ofNat 251719224⟩),(110,none),
  (35,some ⟨.negSucc 473219953,.negSucc 6029311,.ofNat 2376443335⟩),(110,none),
  (49,some ⟨.ofNat 487364,.negSucc 86900735,.ofNat 253797574⟩),(110,none),
  (89,some ⟨.ofNat 17322487,.negSucc 44433407,.ofNat 855389555⟩),(110,none),
  (1,some ⟨.negSucc 152433817,.negSucc 44433407,.ofNat 836085738⟩),(110,none),
  (1,some ⟨.negSucc 2324944,.negSucc 44433407,.ofNat 255545933⟩),(110,none),
  (44,some ⟨.negSucc 944721,.ofNat 223346688,.ofNat 253530550⟩),(110,none),
  (1,some ⟨.ofNat 0,.ofNat 203423744,.ofNat 251658240⟩),(110,none),
  (19,some ⟨.negSucc 26500,.ofNat 132251648,.ofNat 251786605⟩),(110,none),
  (1,some ⟨.ofNat 0,.ofNat 133431296,.ofNat 251658240⟩),(110,none),
  (41,some ⟨.negSucc 253934,.negSucc 80740351,.ofNat 249576519⟩),(110,none),
  (1,some ⟨.ofNat 0,.negSucc 73400319,.ofNat 251658240⟩),(110,none),
  (1,some ⟨.ofNat 109756,.negSucc 67108863,.ofNat 251729889⟩),(110,none),
  (1,some ⟨.ofNat 0,.negSucc 60817407,.ofNat 251658240⟩),(110,none),
  (1,some ⟨.negSucc 1756093,.negSucc 52428799,.ofNat 250511862⟩),(110,none),
  (1,some ⟨.ofNat 0,.negSucc 44040191,.ofNat 251658240⟩),(110,none),
  (14,some ⟨.negSucc 49163080,.negSucc 190840831,.negSucc 57954560⟩),(110,none),
  (96,none),(108,none),
  (14,none),(106,none),
  (19,some ⟨.ofNat 163762203,.negSucc 39845887,.ofNat 469570580⟩),(106,none),
  (12,some ⟨.negSucc 1208336,.negSucc 101318655,.ofNat 253372290⟩),(106,none)]

theorem part31 : SpaceEq knot31 knot32 :=
  KT84.Fold.part_sound (l := steps31) (by decide +kernel)

#print axioms part31
end KT84.Unknot84
