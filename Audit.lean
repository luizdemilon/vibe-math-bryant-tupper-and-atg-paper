import BryantTupper.All

/-! Check the definitions and the statements first, then report the axioms
of the general results, the examples and the finite certificate. -/

-- │ First inspect the structure and the additional hypotheses. A successfully checked
-- │ theorem type does not by itself tell us how the proof was obtained.
open BryantTupper
#print BryantTupper.PseudoDiversity
#print PseudoDiversity.Separated
#print PseudoDiversity.IntersectingSubmodular
-- │ The hull statements should show both intersecting submodularity and agreement on pairs.
-- │ The four-site result concerns a different ground type.
#check PseudoDiversity.insert_convexHull
#check PseudoDiversity.eq_of_convexHull_eq
#check PseudoDiversity.eq_of_convexHull_eq_on
#check PseudoDiversity.le_tree
#check PseudoDiversity.theorem_four
#check FourSites.euclidean
#check FourSites.proper_diameter
#check FourSites.equal_hulls
#check FourSites.values
#check FourSites.not_submodular
#print axioms BryantTupper.PseudoDiversity.mono
#print axioms BryantTupper.PseudoDiversity.pair_eq_zero_iff
#print axioms BryantTupper.PseudoDiversity.pair_triangle
#print axioms PseudoDiversity.toPseudoMetricSpace
#print axioms PseudoDiversity.toMetricSpace
#print axioms BryantTupper.PseudoDiversity.insert_convexHull
#print axioms PseudoDiversity.eq_of_convexHull_eq_on
#print axioms PseudoDiversity.eq_of_convexHull_eq
#print axioms PseudoDiversity.ofIntersecting
#print axioms diameter
#print axioms diameter_pair
#print axioms diameter_separated
#print axioms PseudoDiversity.le_tree
#print axioms PseudoDiversity.theorem_four
#print axioms PseudoDiversity.steinerDiversity
#print axioms PseudoDiversity.steiner_pair
#print axioms FourSites.zeros
#print axioms FourSites.table_mono
#print axioms FourSites.table_overlap
#print axioms FourSites.attained
#print axioms FourSites.model
#print axioms FourSites.separated
#print axioms FourSites.euclidean
#print axioms FourSites.proper_diameter
#print axioms FourSites.midpoint
#print axioms FourSites.equal_hulls
#print axioms FourSites.values
#print axioms FourSites.not_submodular
#print axioms PseudoDiversity.pullback_intersecting
