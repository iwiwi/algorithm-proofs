module

public meta import Lean.Elab.Term
public meta import Hints

/-!
# Upper certificate terms

The elaborator only produces lists of natural numbers constructed using
literals, shifts and bitwise or. The computation supplying them is shared
by the pages in Table.lean, so that no data file is needed.
-/

public meta section
namespace Shellsort.Data
open Lean Elab Term

initialize tableCache : IO.Ref ByteArray ← IO.mkRef ByteArray.empty

private def getLabels : IO ByteArray := do
  let b ← tableCache.get
  if b.size != 0 then return b
  let values := Hints.labels 393660000 (Hints.charges 16003008)
  tableCache.set values
  return values

/-- Split a large numeral to keep the cost of decimal export modest. -/
private def limb (a : Nat) : Nat → Expr
  | 0 => mkRawNatLit a
  | k+1 =>
    let sh := 4096 * 2^k
    let b := limb (a % (1 <<< sh)) k
    let c := limb (a >>> sh) k
    mkApp2 (mkConst ``Nat.lor) b
      (mkApp2 (mkConst ``Nat.shiftLeft) c (mkRawNatLit sh))

elab "boundPage " t:num : term => do
  unless t.getNat < 486 do throwError "incorrect page index"
  let b := Hints.page (← getLabels) t.getNat
  let mut expr := mkApp (mkConst ``List.nil [.zero]) (mkConst ``Nat)
  for j in [:10] do
    let n := Hints.readColumn b (101250*(9-j)) 101250 11
    expr := mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Nat) (limb n 8) expr
  return expr

end Shellsort.Data
