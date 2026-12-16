import Fold
import Knots84

namespace KT84.Unknot84
open KT84.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def steps38 : List (Nat × Option V3) := [
  (1,some ⟨.ofNat 51349721,.negSucc 155317247,.ofNat 351443159⟩),(88,none),
  (0,some ⟨.negSucc 1656,.negSucc 143651839,.ofNat 251666263⟩),(88,none),
  (1,some ⟨.ofNat 0,.negSucc 146014207,.ofNat 251658240⟩),(88,none),
  (7,some ⟨.ofNat 11032,.negSucc 114326399,.ofNat 251134068⟩),(88,none),
  (1,some ⟨.ofNat 0,.negSucc 135067391,.ofNat 251658240⟩),(88,none),
  (42,some ⟨.negSucc 219644000,.ofNat 38502400,.ofNat 510761153⟩),(88,none),
  (48,some ⟨.ofNat 11032,.negSucc 133822975,.ofNat 251134068⟩),(88,none),
  (1,some ⟨.ofNat 0,.negSucc 132578559,.ofNat 251658240⟩),(88,none),
  (77,some ⟨.negSucc 1220320,.negSucc 65323007,.ofNat 253363779⟩),(88,none),
  (1,some ⟨.ofNat 0,.negSucc 48529407,.ofNat 251658240⟩),(88,none),
  (66,some ⟨.negSucc 18427184,.ofNat 203161600,.ofNat 289919353⟩),(88,none),
  (16,some ⟨.negSucc 72430,.ofNat 52699136,.ofNat 251767481⟩),(88,none),
  (1,some ⟨.ofNat 0,.ofNat 53559296,.ofNat 251658240⟩),(88,none),
  (69,some ⟨.ofNat 1170203,.ofNat 88932352,.ofNat 249917932⟩),(88,none),
  (1,some ⟨.ofNat 0,.ofNat 61341696,.ofNat 251658240⟩),(88,none),
  (68,some ⟨.ofNat 75438039,.negSucc 174456831,.ofNat 343708693⟩),(88,none),
  (27,some ⟨.negSucc 9161975,.ofNat 203161600,.ofNat 293125482⟩),(88,none),
  (29,some ⟨.negSucc 360359558,.negSucc 7995391,.ofNat 1295348509⟩),(88,none),
  (25,some ⟨.ofNat 277771895,.ofNat 48496640,.negSucc 476233969⟩),(88,none),
  (12,some ⟨.ofNat 153059,.negSucc 195428351,.ofNat 253749799⟩),(88,none),
  (1,some ⟨.ofNat 0,.negSucc 186646527,.ofNat 251658240⟩),(88,none),
  (16,some ⟨.negSucc 102415774,.negSucc 36306943,.ofNat 411757222⟩),(88,none),
  (50,some ⟨.ofNat 314893,.negSucc 146145279,.ofNat 252077430⟩),(88,none),
  (1,some ⟨.ofNat 0,.negSucc 146538495,.ofNat 251658240⟩),(88,none),
  (26,some ⟨.negSucc 64150529,.negSucc 169016575,.ofNat 222691580⟩),(88,none),
  (21,some ⟨.negSucc 17268967,.ofNat 84754432,.ofNat 312803579⟩),(88,none),
  (9,some ⟨.ofNat 53768835,.ofNat 77594624,.ofNat 187955016⟩),(88,none),
  (1,some ⟨.negSucc 81356583,.ofNat 77594624,.ofNat 269832247⟩),(88,none),
  (13,some ⟨.negSucc 5541844,.ofNat 57901056,.ofNat 262441709⟩),(88,none),
  (7,some ⟨.negSucc 73654976,.negSucc 13991935,.ofNat 366282967⟩),(88,none),
  (30,some ⟨.negSucc 31389,.negSucc 146472959,.ofNat 251648838⟩),(88,none),
  (1,some ⟨.ofNat 0,.negSucc 146669567,.ofNat 251658240⟩),(88,none),
  (23,some ⟨.ofNat 50019,.ofNat 128253952,.ofNat 251537087⟩),(88,none),
  (1,some ⟨.ofNat 0,.ofNat 131727360,.ofNat 251658240⟩),(88,none),
  (69,some ⟨.ofNat 2076643,.ofNat 239337472,.ofNat 251365667⟩),(88,none),
  (1,some ⟨.ofNat 0,.ofNat 235405312,.ofNat 251658240⟩),(88,none),
  (52,some ⟨.negSucc 3627585,.ofNat 57901056,.ofNat 263226986⟩),(88,none),
  (86,some ⟨.negSucc 932813,.ofNat 243269632,.ofNat 253536512⟩),(88,none),
  (1,some ⟨.ofNat 0,.ofNat 255852544,.ofNat 251658240⟩),(88,none),
  (10,some ⟨.negSucc 42621190,.negSucc 13991935,.ofNat 381069668⟩),(88,none),
  (46,some ⟨.negSucc 1964548,.ofNat 251658240,.ofNat 250924350⟩),(88,none),
  (1,some ⟨.ofNat 0,.ofNat 253755392,.ofNat 251658240⟩),(88,none),
  (1,some ⟨.ofNat 1964549,.ofNat 256901120,.ofNat 252392130⟩),(88,none),
  (1,some ⟨.ofNat 0,.ofNat 260046848,.ofNat 251658240⟩),(88,none),
  (80,some ⟨.ofNat 837086107,.ofNat 14155776,.negSucc 15572544⟩),(88,none),
  (34,some ⟨.negSucc 1724292,.ofNat 729088,.ofNat 252851915⟩),(88,none)]

theorem part38 : SpaceEq knot38 knot39 :=
  KT84.Fold.part_sound (l := steps38) (by decide +kernel)

#print axioms part38
end KT84.Unknot84
