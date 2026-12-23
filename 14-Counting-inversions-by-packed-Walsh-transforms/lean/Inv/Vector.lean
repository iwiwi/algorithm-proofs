module

public import Inv.Problem

@[expose] public section
namespace Inv

/-- Count inversions ending at a given in-range zero-based index. -/
def inversionsEndingAt (xs : List Nat) (i : Nat) : Nat :=
  ((List.range i).map fun j => if xs[i]?.getD 0 < xs[j]?.getD 0 then 1 else 0).sum

end Inv
