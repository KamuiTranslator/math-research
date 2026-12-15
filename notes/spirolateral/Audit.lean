-- R2. A separate consumer imports the target and proof by name.
import Target
import Solution
open Spiral
example : Spiral.Statement := Spiral.generating_function
#print Spiral.Statement
#print axioms Spiral.phase
#print axioms Spiral.ranking
#print axioms Spiral.original
#print axioms Spiral.outside
#print axioms Spiral.counted_eq
#print axioms Spiral.three_formulas
#print axioms Spiral.generating_function
#eval (List.range 10).map (seq 0)
