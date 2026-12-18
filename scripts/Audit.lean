import GuardStrips

open GuardStrips

-- Run with: lake env lean scripts/Audit.lean
#print axioms GuardStrips.finish_spec
#print axioms GuardStrips.certified
#print axioms GuardStrips.Exact.census_of_close
#print axioms GuardStrips.Exact.Relation.succ
#print axioms GuardStrips.Exact.count_recurrence

#print axioms GuardStrips.height1
#print axioms GuardStrips.height2
#print axioms GuardStrips.height3
#print axioms GuardStrips.rectangle_four
#print axioms GuardStrips.height5
#print axioms GuardStrips.rectangle_six
#print axioms GuardStrips.Exact.six_census
#print axioms GuardStrips.Exact.classification

-- The universal theorems do NOT depend on the native finite strip checks.
#print axioms GuardStrips.rectangle_seven
#print axioms GuardStrips.eventual_periodicity
#print axioms GuardStrips.Rings.audit_ok
#print axioms GuardStrips.Rings.square_legal
#print axioms GuardStrips.Rings.square_count
#print axioms GuardStrips.Rings.bounded_deficit

-- V3: the sharp constant and its matching obstruction are kernel-only.
#print axioms GuardStrips.Rings.legal_to_valid
#print axioms GuardStrips.Rings.SevenBound.upper
#print axioms GuardStrips.Rings.Optimal.sharp_lower
#print axioms GuardStrips.Rings.Optimal.off_seven
#print axioms GuardStrips.Rings.Optimal.no_loss
#print axioms GuardStrips.Rings.Optimal.strict_surplus
#print axioms GuardStrips.Rings.Optimal.seven_exact
#print axioms GuardStrips.Rings.Optimal.best_constant

-- V4: integer evaluation, converse coordinate bridge and growing surplus.
#print axioms GuardStrips.Digits.formula
#print axioms GuardStrips.Digits.square_formula
#print axioms GuardStrips.Rings.valid_to_legal
#print axioms GuardStrips.Rings.exact_square
#print axioms GuardStrips.Rings.Diagonal.square_legal
#print axioms GuardStrips.Rings.Diagonal.painted_lower
#print axioms GuardStrips.Rings.linear_surplus
