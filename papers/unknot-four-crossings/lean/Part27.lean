import Fold
import Knots84

namespace KT84.Unknot84
open KT84.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def steps27 : List (Nat × Option V3) := [
  (120,none),(39,some ⟨.negSucc 1078763,.ofNat 175112192,.ofNat 253456660⟩),
  (120,none),(1,some ⟨.ofNat 0,.ofNat 171966464,.ofNat 251658240⟩),
  (120,none),(42,some ⟨.negSucc 82317908,.ofNat 199229440,.ofNat 480960626⟩),
  (120,none),(37,some ⟨.negSucc 66590502,.negSucc 163577855,.ofNat 492100372⟩),
  (120,none),(117,some ⟨.negSucc 12102292,.negSucc 62914559,.ofNat 300513222⟩),
  (120,none),(1,some ⟨.negSucc 11365733,.negSucc 62914559,.ofNat 300689810⟩),
  (120,none),(117,some ⟨.ofNat 4188947,.negSucc 112197631,.ofNat 256352401⟩),
  (120,none),(70,some ⟨.negSucc 107414,.ofNat 207618048,.ofNat 253752639⟩),
  (120,none),(1,some ⟨.ofNat 0,.ofNat 239075328,.ofNat 251658240⟩),
  (120,none),(49,some ⟨.negSucc 965929,.negSucc 158072831,.ofNat 253519698⟩),
  (120,none),(1,some ⟨.ofNat 0,.negSucc 166199295,.ofNat 251658240⟩),
  (120,none),(1,some ⟨.ofNat 241482,.negSucc 173015039,.ofNat 251192875⟩),
  (120,none),(1,some ⟨.ofNat 0,.negSucc 179830783,.ofNat 251658240⟩),
  (120,none),(72,some ⟨.ofNat 132781808,.ofNat 184549376,.ofNat 445656332⟩),
  (120,none),(60,some ⟨.negSucc 1565953,.negSucc 192413695,.ofNat 250263309⟩),
  (120,none),(1,some ⟨.ofNat 0,.negSucc 204472319,.ofNat 251658240⟩),
  (120,none),(38,some ⟨.ofNat 350333,.negSucc 98041855,.ofNat 252049706⟩),
  (120,none),(67,some ⟨.ofNat 172287059,.negSucc 44040191,.ofNat 480903396⟩),
  (120,none),(79,some ⟨.ofNat 141229331,.ofNat 184549376,.ofNat 439595848⟩),
  (120,none),(89,some ⟨.negSucc 4947085,.negSucc 191365119,.ofNat 262655365⟩),
  (120,none),(70,some ⟨.ofNat 580016,.negSucc 127664127,.ofNat 253673588⟩),
  (120,none),(1,some ⟨.ofNat 0,.negSucc 142082047,.ofNat 251658240⟩),
  (120,none),(84,some ⟨.ofNat 56468630,.ofNat 184549376,.ofNat 479863328⟩),
  (120,none),(11,some ⟨.negSucc 82142901,.ofNat 106954752,.ofNat 474790452⟩),
  (120,none),(24,some ⟨.ofNat 66184,.ofNat 175112192,.ofNat 251545105⟩),
  (120,none),(1,some ⟨.ofNat 0,.ofNat 169869312,.ofNat 251658240⟩),
  (120,none),(1,some ⟨.negSucc 1058936,.ofNat 163840000,.ofNat 253468406⟩),
  (120,none),(1,some ⟨.ofNat 0,.ofNat 157810688,.ofNat 251658240⟩),
  (120,none),(60,some ⟨.ofNat 6662459,.negSucc 90177535,.ofNat 482718041⟩),
  (120,none),(10,some ⟨.negSucc 663193,.ofNat 127401984,.ofNat 253647768⟩),
  (120,none),(1,some ⟨.ofNat 0,.ofNat 128974848,.ofNat 251658240⟩),
  (120,none),(70,some ⟨.negSucc 1400729,.negSucc 190578687,.ofNat 253288778⟩),
  (120,none),(119,none),
  (0,none),(40,some ⟨.negSucc 225489879,.negSucc 147849215,.ofNat 644531721⟩)]

theorem part27 : SpaceEq knot27 knot28 :=
  KT84.Fold.part_sound (l := steps27) (by decide +kernel)

#print axioms part27
end KT84.Unknot84
