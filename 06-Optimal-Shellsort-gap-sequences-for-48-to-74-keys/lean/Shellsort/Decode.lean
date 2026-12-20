module

public import Shellsort.Sweep
public meta import Lean.Elab.Term
public meta import Intervals

/-!
Convert one block of the text certificate to kernel terms consisting only
of constructors and natural number literals. The soundness theorem in
Sweep.lean sees only the decoded data.
-/

public meta section
namespace Shellsort.Text
open Lean

elab "examples " n:num lo:num hi:num s:str : term => do
  let some raw := unpack s.getString n.getNat lo.getNat hi.getNat
    | throwError "incorrect interval records"
  let v := columns raw n.getNat
  let nat := mkConst ``Nat
  let key := mkConst ``Parallel.Key
  let cons := mkConst ``List.cons [.zero]
  let nil := mkConst ``List.nil [.zero]
  let mut bounds := mkApp nil nat
  let mut keys := mkApp nil key
  for j in [:46] do
    bounds := mkApp3 cons nat (mkRawNatLit v[45-j]!) bounds
  for j in [:48] do
    let mut value := mkConst ``Parallel.Key.mk
    for k in [:6] do value := mkApp value (mkRawNatLit v[46+6*(47-j)+k]!)
    keys := mkApp3 cons key value keys
  let list := mkConst ``List [.zero]
  return mkApp4 (mkConst ``Prod.mk [.zero,.zero]) (mkApp list nat) (mkApp list key) bounds keys

end Shellsort.Text
