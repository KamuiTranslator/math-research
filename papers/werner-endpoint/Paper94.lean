import Support94
import ExampleWide94

open Matrix Finset
namespace W93

theorem six_endpoint (C : Matrix (Fin 6) (Word (Fin 4) (Fin 3)) ℂ) (hc : C.rank ≤ 2) :
    0 ≤ form Examples.six C :=
  weightedEndpoint _ Examples.six_frame Examples.six_capacity C hc

#check weightedEndpoint
#check rowSupportEndpoint
#check columnSupportEndpoint
#check separated_frame
#check separated_capacity
#check six_endpoint
#check Examples.six_distinct_sites
#check Examples.six_negative_principal_forms
#check Examples.six_charge_split
#check Examples.seven_not_capacity
#check full_not_frame
#print axioms weightedEndpoint
#print axioms rowSupportEndpoint
#print axioms columnSupportEndpoint
#print axioms separated_frame
#print axioms separated_capacity
#print axioms five_endpoint
#print axioms six_endpoint
#print axioms Examples.six_distinct_sites
#print axioms Examples.six_negative_principal_forms
#print axioms Examples.six_charge_split
#print axioms Examples.seven_not_capacity
#print axioms full_not_frame
end W93
