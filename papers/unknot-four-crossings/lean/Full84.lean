import JoinedEdge
import KT84Edge_K110b

/- The full claim of KT84Plane_K75b with no hypothesis left. -/
namespace KT84.Final
open KT84.Actual

theorem full : FullClaim := KT84.JoinedEdge.full_of_edge KT84.Ray.edge_step

#print full
#print axioms full
#print FullClaim
#print Barrier
#print Step
#print Unknot
end KT84.Final
