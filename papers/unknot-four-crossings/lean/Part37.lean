import Fold
import Knots84

namespace KT84.Unknot84
open KT84.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def steps37 : List (Nat × Option V3) := [
  (83,some ⟨.negSucc 6176041,.ofNat 57901056,.ofNat 262091445⟩),(88,none),
  (29,some ⟨.negSucc 27580525,.negSucc 175636479,.ofNat 302307399⟩),(88,none),
  (31,some ⟨.negSucc 36996404,.ofNat 166559744,.ofNat 326580014⟩),(88,none),
  (41,some ⟨.negSucc 31694041,.ofNat 166395904,.ofNat 317135846⟩),(88,none),
  (59,some ⟨.negSucc 27626015,.ofNat 84754432,.ofNat 308875134⟩),(88,none),
  (11,some ⟨.negSucc 6117276,.ofNat 126353408,.ofNat 264424011⟩),(88,none),
  (67,some ⟨.negSucc 57669921,.negSucc 8511487,.ofNat 511929720⟩),(88,none),
  (45,some ⟨.negSucc 58549235,.negSucc 5633023,.ofNat 516578369⟩),(88,none),
  (23,some ⟨.negSucc 1358148,.negSucc 139459071,.ofNat 257804500⟩),(88,none),
  (51,some ⟨.negSucc 26238688,.ofNat 195035136,.ofNat 370429279⟩),(88,none),
  (9,some ⟨.negSucc 34463909,.ofNat 134021120,.ofNat 407673799⟩),(88,none),
  (61,some ⟨.negSucc 34602615,.ofNat 138936320,.ofNat 408314318⟩),(88,none),
  (13,some ⟨.negSucc 4253267,.ofNat 77594624,.ofNat 334911457⟩),(88,none),
  (5,some ⟨.ofNat 30632025,.ofNat 27017216,.ofNat 462270454⟩),(88,none),
  (49,some ⟨.ofNat 23988508,.negSucc 179306495,.ofNat 298277233⟩),(88,none),
  (15,some ⟨.ofNat 20040296,.negSucc 163700735,.ofNat 290598435⟩),(88,none),
  (49,some ⟨.ofNat 12839732,.negSucc 155317247,.ofNat 276603285⟩),(88,none),
  (11,some ⟨.ofNat 36688243,.negSucc 111214591,.ofNat 310184479⟩),(88,none),
  (21,some ⟨.ofNat 68009045,.negSucc 84672511,.ofNat 350600860⟩),(88,none),
  (7,some ⟨.ofNat 223793075,.ofNat 57869056,.ofNat 562945888⟩),(88,none),
  (57,some ⟨.ofNat 207405624,.ofNat 79036416,.ofNat 527658392⟩),(88,none),
  (13,some ⟨.ofNat 230568813,.ofNat 45088768,.ofNat 558454919⟩),(88,none),
  (9,some ⟨.ofNat 238129350,.ofNat 45088768,.ofNat 568513147⟩),(88,none),
  (73,some ⟨.ofNat 38747757,.negSucc 174850047,.ofNat 295079226⟩),(88,none),
  (25,some ⟨.ofNat 37721121,.negSucc 174456831,.ofNat 297681745⟩),(88,none),
  (59,some ⟨.ofNat 419679037,.ofNat 41156608,.ofNat 218292777⟩),(88,none),
  (37,some ⟨.ofNat 423455040,.ofNat 31981568,.ofNat 151412445⟩),(88,none),
  (63,some ⟨.ofNat 118412926,.negSucc 140574719,.ofNat 203595863⟩),(88,none),
  (17,some ⟨.ofNat 100324526,.negSucc 115081215,.ofNat 101151322⟩),(88,none),
  (5,some ⟨.ofNat 110459940,.negSucc 174456831,.ofNat 295961573⟩),(88,none),
  (20,some ⟨.ofNat 897779,.ofNat 215138304,.ofNat 249762972⟩),(88,none),
  (1,some ⟨.ofNat 0,.ofNat 211124224,.ofNat 251658240⟩),(88,none),
  (82,some ⟨.negSucc 44740713,.ofNat 166559744,.ofNat 322229301⟩),(88,none),
  (11,some ⟨.negSucc 31380733,.ofNat 84754432,.ofNat 306905133⟩),(88,none),
  (18,some ⟨.negSucc 932813,.ofNat 243269632,.ofNat 253536512⟩),(88,none),
  (1,some ⟨.ofNat 0,.ofNat 230686720,.ofNat 251658240⟩),(88,none),
  (57,some ⟨.negSucc 1859,.negSucc 173408255,.ofNat 251657383⟩),(88,none),
  (1,some ⟨.ofNat 0,.negSucc 161218559,.ofNat 251658240⟩),(88,none),
  (79,some ⟨.ofNat 2097099,.ofNat 104595456,.ofNat 251643298⟩),(88,none),
  (1,some ⟨.ofNat 0,.ofNat 233832448,.ofNat 251658240⟩),(88,none),
  (39,some ⟨.negSucc 446133,.negSucc 49889279,.ofNat 253707389⟩),(88,none),
  (1,some ⟨.ofNat 0,.negSucc 20381695,.ofNat 251658240⟩),(88,none),
  (80,some ⟨.negSucc 13859982,.ofNat 203161600,.ofNat 291800173⟩),(88,none),
  (52,some ⟨.negSucc 2075854,.negSucc 144441343,.ofNat 251956354⟩),(88,none),
  (1,some ⟨.ofNat 0,.negSucc 146276351,.ofNat 251658240⟩),(88,none),
  (68,some ⟨.ofNat 51358928,.negSucc 155317247,.ofNat 351438421⟩),(88,none)]

theorem part37 : SpaceEq knot37 knot38 :=
  KT84.Fold.part_sound (l := steps37) (by decide +kernel)

#print axioms part37
end KT84.Unknot84
