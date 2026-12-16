import Barrier
import Tab86K
import Top87J
import Edge87J
import Curl87J

/- KT84.Actual.WordBarrier with no assumption left: the six lists of checks
   that KT84.Barrier.word asks for, each proved by its own set of files. -/
namespace KT84.Floor87

theorem floor : KT84.Actual.WordBarrier :=
  KT84.Barrier.word KT84.Tab86.root KT84.Tab86.down KT84.Tab86.sides KT84.Top87.tops KT84.Edge87.edges KT84.Curl87.curls

#print axioms floor
end KT84.Floor87
