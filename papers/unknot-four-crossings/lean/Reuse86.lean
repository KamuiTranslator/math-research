import AllKinkDown

namespace KT84.Reuse86
open H7.Raw H7.Raw.Local KT84.Surface KT84.Guarded KT84.Down08

theorem all_birth {rows : List Cell} {parent high : Cell}
    (source : crossings parent.val=86) (target : crossings high.val=87)
    (keep : kept rows parent.val) (menu : Adequate rows (decode parent.val))
    (short : KT84.AllKinkDown.Short rows) (up : relation.birth parent.val high.val) :
    ∀ y, relation.lower high.val y → kept rows y := by
  cases up.2.2 with
  | @one w i p h lo gap hi => exact KT84.AllKinkDown.all p h source keep menu short lo hi
  | @two w i g p h r lo gap hi =>
    have a := hi.2
    have b := lo.1.2
    rw [addII_length] at a
    omega

/-- Any verified reduction 87→86 supplies the reverse RI birth; a table
    witness for its 86 endpoint can be in any valid representation. The
    test does not care whether the original 87 state arose by RI or RII. -/
theorem all_reducible {rows : List Cell} {row parent high : Cell}
    (stored : kept rows row.val) (ident : Same row.val parent.val)
    (source : crossings row.val=86) (target : crossings high.val=87)
    (menu : Adequate rows (decode row.val)) (short : KT84.AllKinkDown.Short rows)
    (down : relation.lower high.val parent.val) :
    ∀ y, relation.lower high.val y → kept rows y :=
  all_birth (ident.2.symm.trans source) target (KT84.Guarded.carry stored parent.property ident)
    ((orbit ident.1).mp menu) short (relation.undo _ _ down)

#print axioms all_birth
#print axioms all_reducible
end KT84.Reuse86
