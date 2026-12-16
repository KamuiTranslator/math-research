import JoinedPaint
import PaintOf

/- Paint put into KT84.JoinedPaint. Two statements, EdgeStep and TurnStep,
   remain hypotheses, so this is not the full claim. -/
namespace KT84.JoinedSteps
open KT84.Actual

theorem full_of_steps (edge : EdgeStep) (turn : TurnStep) : FullClaim :=
  KT84.JoinedPaint.full_of_paint (KT84.Turn.paint_of edge turn)

#print axioms full_of_steps
end KT84.JoinedSteps
