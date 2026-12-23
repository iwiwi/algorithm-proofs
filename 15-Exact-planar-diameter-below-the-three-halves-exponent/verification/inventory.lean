module

import Lean
import Solution

/-!
Reproducible index of arithmetic sites in the five compiled programs.
This inspects syntax. It does not replace the magnitude arguments.
Run from lean with lake env lean ../verification/inventory.lean.
-/

open Lean Elab Command

namespace Inventory

def watch : List Name := [
  ``Diameter.Machine.Paid.powerCode, ``Diameter.Machine.Op.bit, ``Diameter.Machine.Op.mul, ``Diameter.Machine.Op.range,
  ``Diameter.Machine.Op.join, ``Diameter.Machine.Op.add, ``Diameter.Machine.Op.sub,
  ``Diameter.Machine.Op.log, ``Diameter.Machine.Op.div, ``Diameter.Machine.Op.rem]

partial def visit (env : Environment) (n : Name) : StateT NameSet IO Unit := do
  if (← get).contains n then return
  modify (·.insert n)
  let some info := env.find? n | return
  let some value := info.value? | return
  let calls := value.getUsedConstants
  let ops := watch.filter fun x => calls.contains x
  if !ops.isEmpty then
    let words := ops.map (fun x => x.getString!)
    IO.println s!"{n} {String.intercalate " " words}"
  for child in calls do
    if child.getRoot == `Diameter || child.getRoot == `Planar then
      visit env child

run_cmd do
  let env ← getEnv
  let programs := [``Diameter.Instance.program, ``Diameter.Instance.signedProgram,
    ``Diameter.Instance.bandProgram, ``Diameter.Instance.phaseProgram,
    ``Diameter.Instance.hubProgram]
  let (_, names) ← (programs.forM (visit env)).run {}
  IO.println s!"Checked {names.toList.length} declarations"

end Inventory
