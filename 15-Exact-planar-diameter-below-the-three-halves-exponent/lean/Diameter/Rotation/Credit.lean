module

public import Std

@[expose] public section

/- Adapted from the rotation-system library in
   Breaking the Two-Thirds Barrier for Online Dynamic Planar Distances
   (Apache License 2.0). Modified for Lean 4.37 and the module system.
   See NOTICE and LICENSE. -/

namespace Planar.Credit

def total {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x::xs => f x + total f xs

end Planar.Credit
