import Fold
import Knots84

namespace KT84.Unknot84
open KT84.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def steps24 : List (Nat × Option V3) := [
  (93,some ⟨.ofNat 113239175,.negSucc 111149055,.ofNat 472221152⟩),(138,none),
  (39,some ⟨.negSucc 140651158,.ofNat 39845888,.ofNat 477558386⟩),(138,none),
  (25,some ⟨.negSucc 45364881,.ofNat 90701824,.ofNat 320969708⟩),(138,none),
  (99,some ⟨.negSucc 294274526,.negSucc 147849215,.ofNat 596038496⟩),(138,none),
  (122,some ⟨.ofNat 30992,.negSucc 51904511,.ofNat 251647599⟩),(138,none),
  (1,some ⟨.ofNat 0,.negSucc 11534335,.ofNat 251658240⟩),(138,none),
  (17,some ⟨.negSucc 316824,.negSucc 177733631,.ofNat 253731322⟩),(138,none),
  (1,some ⟨.ofNat 0,.negSucc 179306495,.ofNat 251658240⟩),(138,none),
  (76,some ⟨.negSucc 183132715,.ofNat 213909504,.ofNat 475586858⟩),(138,none),
  (137,none),(0,none),
  (28,some ⟨.negSucc 161580323,.negSucc 163577855,.ofNat 441759563⟩),(136,none),
  (131,some ⟨.ofNat 112612545,.negSucc 27262975,.ofNat 466226763⟩),(136,none),
  (5,some ⟨.negSucc 179489326,.negSucc 142606335,.negSucc 12334029⟩),(136,none),
  (1,some ⟨.ofNat 85500205,.negSucc 134217727,.ofNat 216954739⟩),(136,none),
  (84,some ⟨.negSucc 374888,.ofNat 59244544,.ofNat 253721612⟩),(136,none),
  (1,some ⟨.ofNat 0,.ofNat 55574528,.ofNat 251658240⟩),(136,none),
  (125,some ⟨.ofNat 273144,.ofNat 79691776,.ofNat 253737528⟩),(136,none),
  (1,some ⟨.ofNat 0,.ofNat 54001664,.ofNat 251658240⟩),(136,none),
  (55,some ⟨.negSucc 167112,.negSucc 126091263,.ofNat 252155182⟩),(136,none),
  (1,some ⟨.ofNat 0,.negSucc 130547711,.ofNat 251658240⟩),(136,none),
  (3,some ⟨.negSucc 306435,.negSucc 164102143,.ofNat 253732883⟩),(136,none),
  (1,some ⟨.ofNat 0,.negSucc 149946367,.ofNat 251658240⟩),(136,none),
  (31,some ⟨.ofNat 30992,.negSucc 49283071,.ofNat 251647599⟩),(136,none),
  (1,some ⟨.ofNat 0,.negSucc 87031807,.ofNat 251658240⟩),(136,none),
  (76,some ⟨.ofNat 328663374,.ofNat 131072000,.ofNat 846359608⟩),(136,none),
  (1,some ⟨.ofNat 63428,.ofNat 131072000,.ofNat 251714727⟩),(136,none),
  (1,some ⟨.ofNat 84825,.ofNat 131072000,.ofNat 251662560⟩),(136,none),
  (1,some ⟨.ofNat 22517,.ofNat 131072000,.ofNat 251576344⟩),(136,none),
  (1,some ⟨.negSucc 54921,.ofNat 131072000,.ofNat 251723028⟩),(136,none),
  (70,some ⟨.negSucc 1728787,.negSucc 101187583,.ofNat 252845395⟩)]

theorem part24 : SpaceEq knot24 knot25 :=
  KT84.Fold.part_sound (l := steps24) (by decide +kernel)

#print axioms part24
end KT84.Unknot84
