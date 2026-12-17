module

import all LeanExport.Basic
meta import LeanExport.Basic

/-!
Export every safe, total declaration in this project, including internal
helpers. The environment is read as data. The unmodified Lean exporter
supplies the transitive closure, and the external kernels perform the check.
-/

open Lean

public def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Sorting}] {}
  let mut roots : Array Name := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`Sorting).isPrefixOf mod then
      for c in data.constants do
        if c.isUnsafe || c.isPartial then continue
        roots := roots.push c.name
  for name in [`Sorting.Pooling.produce,
               `Sorting.Pooling.achieved,
               `Sorting.Pooling.constant_pos,
               `ComparisonSorting.power_bound,
               `ComparisonSorting.power_insertion,
               `Sorting.Pooling.power_excess,
               `Sorting.Pooling.code_bound,
               `ComparisonSorting.power_solution,
               `ComparisonSorting.power_extension,
               `FiniteSorting.power_solution,
               `Sorting.Live.Board.execute,
               `Sorting.Live.available,
               `Sorting.Live.bound,
               `Sorting.Live.excess,
               `ComparisonSorting.live_bound,
               `ComparisonSorting.live_insertion,
               `ComparisonSorting.live_solution,
               `ComparisonSorting.live_extension,
               `ExactSorting.live_bound,
               `ExactSorting.live_code,
               `FiniteSorting.live_solution,
               `ComparisonSorting.solution, `ComparisonSorting.all_n,
               `ComparisonSorting.minimum, `ComparisonSorting.bound,
               `Sorting.power_saving, `Sorting.uniform_excess, `FiniteSorting.certificate,
               `Sorting.Steady.round, `Sorting.Fine.rate,
               `ComparisonSorting.insertion_one, `ExactSorting.optimal, `ExactSorting.all_n,
               `ExactSorting.certificate] do
    unless roots.contains name do
      throw <| IO.userError s!"Missing theorem {name}"
  IO.eprintln s!"Exporting {roots.size} project declarations plus dependencies."
  LeanExport.dumpEnv env (some roots.toList)
