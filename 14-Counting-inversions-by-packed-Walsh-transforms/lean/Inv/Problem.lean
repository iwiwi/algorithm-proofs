module

public import Inv.Machine

@[expose] public section
namespace Inv

/-- Count index pairs with the earlier value strictly larger. The two range
bounds keep every access in the list. The default value is never needed. -/
def inversions (xs : List Nat) : Nat :=
  ((List.range xs.length).map fun i =>
    ((List.range xs.length).map fun j =>
      if i < j ∧ xs[j]?.getD 0 < xs[i]?.getD 0 then 1 else 0).sum).sum

end Inv
