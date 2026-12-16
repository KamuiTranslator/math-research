import Fold
import Knots84

namespace KT84.Unknot84
open KT84.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def steps23 : List (Nat × Option V3) := [
  (1,some ⟨.ofNat 0,.ofNat 234881024,.ofNat 251658240⟩),(140,none),
  (67,some ⟨.ofNat 427607,.negSucc 137887743,.ofNat 253711335⟩),(140,none),
  (1,some ⟨.ofNat 0,.negSucc 141557759,.ofNat 251658240⟩),(140,none),
  (25,some ⟨.ofNat 273144,.ofNat 100925440,.ofNat 253737528⟩),(140,none),
  (1,some ⟨.ofNat 0,.ofNat 105381888,.ofNat 251658240⟩),(140,none),
  (97,some ⟨.negSucc 761653,.negSucc 102236159,.ofNat 253612192⟩),(140,none),
  (1,some ⟨.ofNat 0,.negSucc 85983231,.ofNat 251658240⟩),(140,none),
  (25,some ⟨.negSucc 1078763,.ofNat 170917888,.ofNat 253456660⟩),(140,none),
  (1,some ⟨.ofNat 0,.ofNat 178257920,.ofNat 251658240⟩),(140,none),
  (121,some ⟨.ofNat 1242795,.negSucc 101449727,.ofNat 253347473⟩),(140,none),
  (1,some ⟨.ofNat 0,.negSucc 95944703,.ofNat 251658240⟩),(140,none),
  (79,some ⟨.ofNat 294771,.ofNat 29491200,.ofNat 251224664⟩),(140,none),
  (1,some ⟨.ofNat 0,.ofNat 30670848,.ofNat 251658240⟩),(140,none),
  (125,some ⟨.negSucc 715533,.ofNat 165806080,.ofNat 253629549⟩),(140,none),
  (1,some ⟨.ofNat 0,.ofNat 164888576,.ofNat 251658240⟩),(140,none),
  (27,some ⟨.ofNat 1328421,.negSucc 165675007,.ofNat 253280998⟩),(140,none),
  (1,some ⟨.ofNat 0,.negSucc 190840831,.ofNat 251658240⟩),(140,none),
  (62,some ⟨.ofNat 1199401,.negSucc 62914559,.ofNat 276795466⟩),(140,none),
  (139,none),(0,none),
  (47,some ⟨.negSucc 25225,.ofNat 151846912,.ofNat 252181921⟩),(138,none),
  (1,some ⟨.ofNat 0,.ofNat 165281792,.ofNat 251658240⟩),(138,none),
  (80,some ⟨.negSucc 561697100,.negSucc 130023423,.ofNat 29649374⟩),(138,none),
  (113,some ⟨.negSucc 48377033,.negSucc 163577855,.ofNat 496416031⟩),(138,none),
  (93,some ⟨.negSucc 123993509,.ofNat 190447616,.ofNat 641352130⟩),(138,none),
  (1,some ⟨.negSucc 136619075,.ofNat 190447616,.ofNat 637107259⟩),(138,none),
  (132,some ⟨.ofNat 60583,.ofNat 148176896,.ofNat 253754517⟩),(138,none),
  (1,some ⟨.ofNat 0,.ofNat 131072000,.ofNat 251658240⟩),(138,none),
  (114,some ⟨.negSucc 110060150,.ofNat 190316544,.ofNat 630249470⟩),(138,none),
  (1,some ⟨.negSucc 134711365,.ofNat 190316544,.ofNat 622194883⟩),(138,none)]

theorem part23 : SpaceEq knot23 knot24 :=
  KT84.Fold.part_sound (l := steps23) (by decide +kernel)

#print axioms part23
end KT84.Unknot84
