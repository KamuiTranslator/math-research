import Fold
import Knots84

namespace KT84.Unknot84
open KT84.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def steps34 : List (Nat × Option V3) := [
  (40,some ⟨.negSucc 102750716,.ofNat 106954752,.ofNat 466082423⟩),(100,none),
  (99,some ⟨.negSucc 1343393,.negSucc 33554431,.ofNat 272166377⟩),(100,none),
  (51,some ⟨.ofNat 49348439,.negSucc 161480703,.ofNat 122342262⟩),(100,none),
  (26,some ⟨.negSucc 299248,.ofNat 200146944,.ofNat 252088737⟩),(100,none),
  (1,some ⟨.ofNat 0,.ofNat 202113024,.ofNat 251658240⟩),(100,none),
  (80,some ⟨.ofNat 116458382,.negSucc 184549375,.ofNat 477982130⟩),(100,none),
  (6,some ⟨.ofNat 318807,.negSucc 142716927,.ofNat 252074461⟩),(100,none),
  (1,some ⟨.ofNat 0,.negSucc 144703487,.ofNat 251658240⟩),(100,none),
  (60,some ⟨.negSucc 11240395,.ofNat 41549824,.ofNat 270287840⟩),(100,none),
  (2,some ⟨.negSucc 1222557,.negSucc 65535,.ofNat 253362176⟩),(100,none),
  (1,some ⟨.ofNat 0,.ofNat 10485760,.ofNat 251658240⟩),(100,none),
  (45,some ⟨.ofNat 5248,.negSucc 136307711,.ofNat 251625895⟩),(100,none),
  (1,some ⟨.ofNat 0,.negSucc 131727359,.ofNat 251658240⟩),(100,none),
  (1,some ⟨.negSucc 40581,.negSucc 97320959,.ofNat 251782871⟩),(100,none),
  (1,some ⟨.ofNat 0,.negSucc 62914559,.ofNat 251658240⟩),(100,none),
  (1,none),(0,none),
  (95,some ⟨.ofNat 407122,.negSucc 171311103,.ofNat 252154969⟩),(98,none),
  (39,some ⟨.ofNat 2364148,.negSucc 33554431,.ofNat 272073900⟩),(98,none),
  (12,some ⟨.ofNat 407046,.ofNat 37027840,.ofNat 251327799⟩),(98,none),
  (1,some ⟨.ofNat 0,.ofNat 33685504,.ofNat 251658240⟩),(98,none),
  (0,some ⟨.negSucc 138450377,.ofNat 140574720,.ofNat 414546885⟩),(98,none),
  (4,some ⟨.negSucc 1182435,.ofNat 98893824,.ofNat 253390259⟩),(98,none),
  (1,some ⟨.ofNat 0,.ofNat 63963136,.ofNat 251658240⟩),(98,none),
  (50,some ⟨.negSucc 233473611,.negSucc 147849215,.ofNat 639840324⟩),(98,none),
  (19,some ⟨.negSucc 1118722,.ofNat 139722752,.ofNat 256726696⟩),(98,none),
  (82,some ⟨.negSucc 12,.negSucc 75235327,.ofNat 251657984⟩),(98,none),
  (1,some ⟨.ofNat 0,.negSucc 87556095,.ofNat 251658240⟩),(98,none),
  (61,some ⟨.ofNat 3235,.negSucc 141602815,.ofNat 251665766⟩),(98,none),
  (1,some ⟨.ofNat 0,.negSucc 142204927,.ofNat 251658240⟩),(98,none),
  (58,some ⟨.negSucc 85029969,.ofNat 190316544,.ofNat 636644552⟩),(98,none),
  (97,none),(96,none),
  (7,some ⟨.ofNat 2352463,.negSucc 41287679,.ofNat 269671860⟩),(96,none),
  (42,some ⟨.ofNat 957231,.negSucc 84541439,.ofNat 253524186⟩),(96,none),
  (1,some ⟨.ofNat 0,.negSucc 93585407,.ofNat 251658240⟩),(96,none),
  (84,some ⟨.negSucc 11201242,.ofNat 41549824,.ofNat 270311407⟩),(96,none),
  (80,some ⟨.ofNat 5408,.ofNat 94240768,.ofNat 251625921⟩),(96,none),
  (1,some ⟨.ofNat 0,.ofNat 119275520,.ofNat 251658240⟩),(96,none),
  (78,some ⟨.negSucc 116957541,.ofNat 79691776,.ofNat 457566136⟩),(96,none),
  (81,some ⟨.negSucc 233065837,.negSucc 147849215,.ofNat 640085290⟩),(96,none),
  (73,some ⟨.ofNat 110897028,.negSucc 27262975,.ofNat 467118412⟩),(96,none),
  (49,some ⟨.negSucc 8215145,.negSucc 41287679,.ofNat 267861202⟩),(96,none),
  (95,none)]

theorem part34 : SpaceEq knot34 knot35 :=
  KT84.Fold.part_sound (l := steps34) (by decide +kernel)

#print axioms part34
end KT84.Unknot84
