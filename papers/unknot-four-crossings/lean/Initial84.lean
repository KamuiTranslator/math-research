import Reads84
import Part00
import Part01
import Part02
import Part03
import Part04
import Part05
import Part06
import Part07
import Part08
import Part09
import Part10
import Part11
import Part12
import Part13
import Part14
import Part15
import Part16
import Part17
import Part18
import Part19
import Part20
import Part21
import Part22
import Part23
import Part24
import Part25
import Part26
import Part27
import Part28
import Part29
import Part30
import Part31
import Part32
import Part33
import Part34
import Part35
import Part36
import Part37
import Part38
import Part39
import Part40
import Part41

/- InitialActual of KT84Actual_K72: the picture d84 is the picture of a
   polygon in space that folds down to a triangle. -/
namespace KT84.Unknot84
open KT84.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem chain : SpaceEq knot00 knot42 :=
  (((((((((((((((((((((((((((((((((((((((((part00.trans part01).trans part02).trans part03).trans part04).trans part05).trans
    part06).trans part07).trans part08).trans part09).trans part10).trans part11).trans
    part12).trans part13).trans part14).trans part15).trans part16).trans part17).trans
    part18).trans part19).trans part20).trans part21).trans part22).trans part23).trans
    part24).trans part25).trans part26).trans part27).trans part28).trans part29).trans
    part30).trans part31).trans part32).trans part33).trans part34).trans part35).trans
    part36).trans part37).trans part38).trans part39).trans part40).trans part41)

theorem flat : Unknot knot00 :=
  KT84.Fold.unknot_of (a := ⟨.negSucc 111353446,.ofNat 138690560,.ofNat 381971689⟩) (b := ⟨.negSucc 26237808,.ofNat 195035136,.ofNat 370429473⟩)
    (c := ⟨.ofNat 0,.ofNat 229113856,.ofNat 251658240⟩) chain (by decide +kernel)

theorem initial : InitialActual := ⟨knot00,regular,spells,flat⟩

#print axioms initial
end KT84.Unknot84
