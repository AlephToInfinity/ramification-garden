import HypercubeLaw
open Cube Cube.Law
#print Cube.law
#check @product_law
#check @complete_law
#print Cube.Law.admissible
#check @general_spectrum
#check @general_bound
#check @general_realize
#check @every_place_counts
#check @complete_law_any_door
#check @never_five
#check @never_twenty_seven
#check @mersenne
#check @three_iff
#check @seven_iff
#check @square_answer
#check @cube_answer
#check @four_answer
#check @five_dimensions
#print axioms product_law
#print axioms complete_law
#print axioms general_spectrum
#print axioms every_place_counts
#print axioms never_five
#print axioms never_twenty_seven
#print axioms three_iff
#print axioms seven_iff
#print axioms cube_answer
#print axioms four_answer
#print axioms five_dimensions
#eval [1,2,3,4,5,6,7].map fun D => ((List.range (2^D+1)).filter fun k => k ≤ 1 || (allowed D).contains k)
