module
public import Lean

@[expose] public section

/-! Local, independent of the source elaboration pass. Load only the standard
library into the destination. Recheck project declarations and inspect the
actual dependencies of the final theorem in the resulting environment. -/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let root := `Reach.Model.verified_planar
  let base ← importModules #[{module := `Init}, {module := `Std}] {} (trustLevel := 0)
  let built ← importModules #[{module := `Reach}] {} (trustLevel := 0)
  let mut table : Std.HashMap Name ConstantInfo := {}
  let mut checked := base.toKernelEnv
  let mut mods := 0
  for mod in built.header.moduleNames, data in built.header.moduleData do
    if (`Reach).isPrefixOf mod then
      mods := mods+1
      let mut batch : Std.HashMap Name ConstantInfo := {}
      for ci in data.constants do
        if let .axiomInfo _ := ci then
          throw <| IO.userError s!"unexpected project postulate {ci.name}"
        if !base.contains ci.name && !table.contains ci.name then
          table := table.insert ci.name ci
          batch := batch.insert ci.name ci
      -- Per-module replay keeps distinct elaborator-private names in their
      -- own scopes. Only the checked kernel environment crosses the boundary.
      checked ← Kernel.Environment.replay batch checked
  if base.contains root || !table.contains root then
    throw <| IO.userError "missing or already imported root"
  let mut count := 0
  for (_, ci) in table do
    if !ci.isPartial && !ci.isUnsafe then count := count+1
  IO.println s!"Project modules {mods}, safe constants for replay {count}"
  let mut hits := 0
  for (n, ci) in table do
    unless ci.isPartial || ci.isUnsafe do
      let some found := checked.find? n
        | throw <| IO.userError s!"missing {n}"
      unless found.type == ci.type && found.value? (allowOpaque := true) == ci.value? (allowOpaque := true) do
        throw <| IO.userError s!"replay mismatch for {n}"
      hits := hits+1
  IO.println s!"Replayed {hits} constants over Init and Std"
  -- Walk the replayed kernel environment, including opaque bodies. Do not
  -- rely on the cached dependency lists of imported modules.
  let mut visited : NameSet := {}
  let mut axioms : NameSet := {}
  let mut todo := [root]
  while !todo.isEmpty do
    let n :: rest := todo | throw <| IO.userError "empty stack"
    todo := rest
    if visited.contains n then continue
    visited := visited.insert n
    let some ci := checked.find? n | throw <| IO.userError s!"missing dependency {n}"
    if let .axiomInfo _ := ci then
      unless [`propext, `Classical.choice, `Quot.sound].contains n do
        throw <| IO.userError s!"unexpected postulate {n}"
      axioms := axioms.insert n
    for dep in ci.getUsedConstantsAsSet do
      unless visited.contains dep do todo := dep :: todo
  IO.println s!"Root {root}, axioms {axioms.toList}"
  let mut deps := 0
  let mut entries := #[]
  for (n, ci) in table do
    if visited.contains n then
      if ci.isPartial || ci.isUnsafe then
        throw <| IO.userError s!"skipped dependency {n}"
      deps := deps+1
      if let .thmInfo _ := ci then entries := entries.push n.toString
  IO.println s!"Root closure includes {deps} project constants"
  IO.FS.writeFile "results/ram-dependencies.txt"
    (String.intercalate "\n" ((entries.qsort (· < ·)).toList ++ [""]))
