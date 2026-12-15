-- R3. Check exactly the imported target, then audit transitive axioms.
import Raw
import Complete
open Spiral
example : RawStatement := full_result
#print Spiral.RawStatement
#print axioms Spiral.direction
#print axioms Spiral.as_step
#print axioms Spiral.whole_periods
#print axioms Spiral.least_return
#print axioms Spiral.covered_count
#print axioms Spiral.raw_sequence
#print axioms Spiral.full_result
#eval (List.range 10).map (rawSeq 0)
