module

import Sorting.Solver
meta import Sorting.Solver
meta import Sorting.Problem
meta import Sorting.Optimal
open ExactSorting

/-!
All evaluation here is for illustration. The proof of optimality
in Sorting/Solver.lean applies to every natural number.
-/

#eval (List.range 8).map fun n => (n, (solver n).height)

def keys : Fin 6 → ℕ := ![8,4,11,5,7,2]
#eval (List.finRange 6).map (sort keys)
#eval (List.finRange 6).map (keys ∘ sort keys)
#eval (solver 6).cost keys
