module

public import Std

@[expose] public section

/- Adapted from the rotation-system library in
   Breaking the Two-Thirds Barrier for Online Dynamic Planar Distances
   (Apache License 2.0). Modified for Lean 4.37 and the module system.
   See NOTICE and LICENSE. -/

namespace Planar.Reporting


def NoFour (p : Nat → Prop) (n : Nat) :=
  ∀ i j k l, i < j → j < k → k < l → l < n →
    ¬ ((p i ↔ p k) ∧ (p j ↔ p l) ∧ ¬ (p i ↔ p j))

end Planar.Reporting
