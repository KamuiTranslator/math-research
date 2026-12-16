import JoinedSteps
import TurnStep

/- TurnStep put into KT84.JoinedSteps. One statement, EdgeStep, remains a
   hypothesis, so this is not the full claim. -/
namespace KT84.JoinedEdge
open KT84.Actual

theorem full_of_edge (edge : EdgeStep) : FullClaim :=
  KT84.JoinedSteps.full_of_steps edge KT84.Turn.turn_step

#print axioms full_of_edge
end KT84.JoinedEdge
