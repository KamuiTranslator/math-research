import Fold
import Knots84

namespace KT84.Unknot84
open KT84.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def steps39 : List (Nat × Option V3) := [
  (1,some ⟨.ofNat 0,.negSucc 34455551,.ofNat 251658240⟩),(88,none),
  (70,some ⟨.negSucc 85200542,.negSucc 8511487,.ofNat 504260557⟩),(88,none),
  (5,some ⟨.negSucc 212777663,.ofNat 38502400,.ofNat 516428843⟩),(88,none),
  (54,some ⟨.ofNat 1995491,.ofNat 76218368,.ofNat 252303267⟩),(88,none),
  (1,some ⟨.ofNat 0,.ofNat 229113856,.ofNat 251658240⟩),(88,none),
  (1,some ⟨.negSucc 498872,.ofNat 231866368,.ofNat 251496983⟩),(88,none),
  (1,some ⟨.ofNat 0,.ofNat 234618880,.ofNat 251658240⟩),(88,none),
  (57,some ⟨.negSucc 446133,.negSucc 30937087,.ofNat 253707389⟩),(88,none),
  (1,some ⟨.ofNat 0,.negSucc 41492479,.ofNat 251658240⟩),(88,none),
  (70,some ⟨.negSucc 58160095,.negSucc 36306943,.ofNat 432594909⟩),(88,none),
  (24,some ⟨.negSucc 932813,.ofNat 260046848,.ofNat 253536512⟩),(88,none),
  (1,some ⟨.ofNat 0,.ofNat 264241152,.ofNat 251658240⟩),(88,none),
  (32,some ⟨.ofNat 17583955,.negSucc 175636479,.ofNat 306583892⟩),(88,none),
  (48,some ⟨.negSucc 1724292,.negSucc 39733247,.ofNat 252851915⟩),(88,none),
  (1,some ⟨.ofNat 0,.negSucc 45010943,.ofNat 251658240⟩),(88,none),
  (20,some ⟨.negSucc 41230759,.negSucc 13991935,.ofNat 381519351⟩),(88,none),
  (18,some ⟨.ofNat 314893,.negSucc 145948671,.ofNat 252077430⟩),(88,none),
  (1,some ⟨.ofNat 0,.negSucc 145358847,.ofNat 251658240⟩),(88,none),
  (1,some ⟨.negSucc 314892,.negSucc 144306175,.ofNat 251239050⟩),(88,none),
  (1,some ⟨.ofNat 0,.negSucc 143253503,.ofNat 251658240⟩),(88,none),
  (1,some ⟨.ofNat 1259570,.negSucc 139160447,.ofNat 253335002⟩),(88,none),
  (1,some ⟨.ofNat 0,.negSucc 135067391,.ofNat 251658240⟩),(88,none),
  (39,some ⟨.negSucc 994328,.negSucc 135195903,.ofNat 253504684⟩),(88,none),
  (1,some ⟨.ofNat 0,.negSucc 139057663,.ofNat 251658240⟩),(88,none),
  (73,some ⟨.ofNat 1259738,.negSucc 145719295,.ofNat 253334876⟩),(88,none),
  (1,some ⟨.ofNat 0,.negSucc 146735103,.ofNat 251658240⟩),(88,none),
  (41,some ⟨.negSucc 932813,.ofNat 246677504,.ofNat 253536512⟩),(88,none),
  (1,some ⟨.ofNat 0,.ofNat 229113856,.ofNat 251658240⟩),(88,none),
  (9,some ⟨.negSucc 145103,.ofNat 57081856,.ofNat 252162048⟩),(88,none),
  (1,some ⟨.ofNat 0,.ofNat 60030976,.ofNat 251658240⟩),(88,none),
  (61,some ⟨.ofNat 897779,.ofNat 215138304,.ofNat 249762972⟩),(88,none),
  (1,some ⟨.ofNat 0,.ofNat 219152384,.ofNat 251658240⟩),(88,none),
  (0,some ⟨.negSucc 69213197,.ofNat 138936320,.ofNat 564968636⟩),(88,none),
  (5,some ⟨.negSucc 13705776,.ofNat 84754432,.ofNat 313699528⟩),(88,none),
  (72,some ⟨.negSucc 1964548,.ofNat 252182528,.ofNat 250924350⟩),(88,none),
  (1,some ⟨.ofNat 0,.ofNat 244318208,.ofNat 251658240⟩),(88,none),
  (39,some ⟨.negSucc 975297,.ofNat 62324736,.ofNat 253514807⟩),(88,none),
  (1,some ⟨.ofNat 0,.ofNat 60686336,.ofNat 251658240⟩),(88,none),
  (72,some ⟨.negSucc 18427184,.ofNat 203161600,.ofNat 289919353⟩),(88,none),
  (37,some ⟨.negSucc 137552977,.negSucc 168263295,.ofNat 1504682⟩),(88,none),
  (59,some ⟨.negSucc 6154944,.ofNat 126353408,.ofNat 264405892⟩),(88,none),
  (62,some ⟨.negSucc 1964548,.ofNat 250085376,.ofNat 250924350⟩),(88,none),
  (1,some ⟨.ofNat 0,.ofNat 255852544,.ofNat 251658240⟩),(88,none),
  (11,some ⟨.negSucc 994328,.negSucc 92913919,.ofNat 253504684⟩),(88,none),
  (1,some ⟨.ofNat 0,.negSucc 46770175,.ofNat 251658240⟩),(88,none),
  (51,some ⟨.ofNat 1259570,.negSucc 140884863,.ofNat 253335002⟩),(88,none)]

theorem part39 : SpaceEq knot39 knot40 :=
  KT84.Fold.part_sound (l := steps39) (by decide +kernel)

#print axioms part39
end KT84.Unknot84
