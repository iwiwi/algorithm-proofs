module

public import Lift.PowerSeries

/-! # The all-width upper bound under a numerical hypothesis

Theorem VariableTree.Analysis.all_widths_of_grid in Lift.GridBound uses
the price inequalities on the density and split strip. The alternative
all_widths_of_boxes in Lift.BoxBound uses finitely many endpoint tests.
The paper justifies the inequalities by the interval calculation.
Lift.PowerSeries imports supplementary proofs of the truncation
bounds and directed recurrences used in this calculation.
The supplied table and C++ calculations are external. There are no
external package dependencies.
-/
