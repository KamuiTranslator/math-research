import Fold
import Knots84

namespace KT84.Unknot84
open KT84.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def steps40 : List (Nat × Option V3) := [
  (1,some ⟨.ofNat 0,.negSucc 146702335,.ofNat 251658240⟩),(88,none),
  (1,some ⟨.negSucc 78722,.negSucc 146735103,.ofNat 251553442⟩),(88,none),
  (1,some ⟨.ofNat 0,.negSucc 146767871,.ofNat 251658240⟩),(88,none),
  (40,some ⟨.negSucc 102415774,.negSucc 36306943,.ofNat 411757222⟩),(88,none),
  (39,some ⟨.negSucc 479596331,.negSucc 7995391,.ofNat 1246211279⟩),(88,none),
  (16,some ⟨.negSucc 1899453,.negSucc 207093759,.ofNat 250769353⟩),(88,none),
  (1,some ⟨.ofNat 0,.negSucc 209715199,.ofNat 251658240⟩),(88,none),
  (73,some ⟨.negSucc 912307,.ofNat 131301376,.ofNat 253546557⟩),(88,none),
  (1,some ⟨.ofNat 0,.ofNat 132579328,.ofNat 251658240⟩),(88,none),
  (84,some ⟨.negSucc 469492906,.ofNat 5750784,.ofNat 982301283⟩),(88,none),
  (57,some ⟨.negSucc 58806602,.negSucc 36306943,.ofNat 432385821⟩),(88,none),
  (78,some ⟨.negSucc 1964548,.ofNat 250085376,.ofNat 250924350⟩),(88,none),
  (1,some ⟨.ofNat 0,.ofNat 244318208,.ofNat 251658240⟩),(88,none),
  (72,some ⟨.ofNat 2880113,.negSucc 139459071,.ofNat 257255206⟩),(88,none),
  (7,some ⟨.ofNat 23989584,.negSucc 179306495,.ofNat 298276680⟩),(88,none),
  (29,some ⟨.negSucc 5085628,.ofNat 57163776,.ofNat 267577305⟩),(88,none),
  (77,some ⟨.negSucc 115851934,.negSucc 8511487,.ofNat 491752789⟩),(88,none),
  (0,some ⟨.negSucc 6742,.negSucc 144072703,.ofNat 251133995⟩),(88,none),
  (1,some ⟨.ofNat 0,.negSucc 146341887,.ofNat 251658240⟩),(88,none),
  (55,some ⟨.ofNat 1712092,.negSucc 190971903,.ofNat 250447129⟩),(88,none),
  (1,some ⟨.ofNat 0,.negSucc 177995775,.ofNat 251658240⟩),(88,none),
  (39,some ⟨.negSucc 1220209,.ofNat 200343552,.ofNat 253363858⟩),(88,none),
  (1,some ⟨.ofNat 0,.ofNat 192348160,.ofNat 251658240⟩),(88,none),
  (36,some ⟨.negSucc 46389356,.ofNat 5750784,.ofNat 349808047⟩),(88,none),
  (1,some ⟨.negSucc 666276203,.ofNat 5750784,.ofNat 2318109016⟩),(88,none),
  (2,some ⟨.ofNat 1018058,.negSucc 47209983,.ofNat 249824772⟩),(88,none),
  (1,some ⟨.ofNat 0,.negSucc 45890559,.ofNat 251658240⟩),(88,none),
  (68,some ⟨.negSucc 248560251,.ofNat 68458496,.ofNat 631425040⟩),(88,none),
  (1,some ⟨.negSucc 244583879,.ofNat 68458496,.ofNat 633998072⟩),(88,none),
  (57,some ⟨.ofNat 9221636,.ofNat 14155776,.ofNat 242240722⟩),(88,none),
  (4,some ⟨.ofNat 19683,.negSucc 146759679,.ofNat 251684437⟩),(88,none),
  (1,some ⟨.ofNat 0,.negSucc 146784255,.ofNat 251658240⟩),(88,none),
  (29,some ⟨.negSucc 1021891,.ofNat 157876224,.ofNat 253489574⟩),(88,none),
  (1,some ⟨.ofNat 0,.ofNat 133824512,.ofNat 251658240⟩),(88,none),
  (16,some ⟨.negSucc 2615335,.ofNat 57901056,.ofNat 263496959⟩),(88,none),
  (50,some ⟨.negSucc 1328122,.negSucc 111748671,.ofNat 253281242⟩),(88,none),
  (1,some ⟨.ofNat 0,.negSucc 89674367,.ofNat 251658240⟩),(88,none),
  (1,some ⟨.ofNat 1328123,.ofNat 70899392,.ofNat 250035238⟩),(88,none),
  (1,some ⟨.ofNat 0,.ofNat 231473152,.ofNat 251658240⟩),(88,none),
  (52,some ⟨.negSucc 3004780686,.negSucc 6717439,.ofNat 13853393011⟩),(88,none),
  (17,some ⟨.ofNat 28787716,.negSucc 178257919,.ofNat 307600257⟩),(88,none),
  (27,some ⟨.ofNat 20039024,.negSucc 163700735,.ofNat 290599090⟩),(88,none),
  (31,some ⟨.negSucc 26237808,.ofNat 195035136,.ofNat 370429473⟩),(88,none),
  (66,some ⟨.negSucc 997627,.negSucc 96474111,.ofNat 253502904⟩),(88,none),
  (1,some ⟨.ofNat 0,.negSucc 146178047,.ofNat 251658240⟩),(88,none),
  (47,some ⟨.ofNat 110095,.ofNat 50037120,.ofNat 251587113⟩),(88,none)]

theorem part40 : SpaceEq knot40 knot41 :=
  KT84.Fold.part_sound (l := steps40) (by decide +kernel)

#print axioms part40
end KT84.Unknot84
