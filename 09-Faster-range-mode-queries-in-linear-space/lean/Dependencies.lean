module

import Solution
meta import Lean
import all Lean.Util.CollectAxioms

/- Supplementary dependency inspection. Only the project theorem and
the definitions it uses matter to the kernel proof. -/
open Lean

run_cmd do
  -- Load private parts too. Public views can omit bodies of imported proofs.
  let env ← importModules #[{module := `Solution}] {} (level := .private)
  let (_, closure) := ((CollectAxioms.collect (fun _ _ => none) `RangeMode.static_mode).run env).run {}
  let names := closure.seen.toList.map Prod.fst
  let project := names.filter (fun n => (`RangeMode).isPrefixOf n)
  logInfo m!"static_mode reaches {project.length} constants with the RangeMode prefix"
  for n in [`RangeMode.StaticMode, `RangeMode.AG.range_mode, `RangeMode.AG.ordinary_online, `RangeMode.AG.ordinary_assembler,
      `RangeMode.AG.Assembler.direct, `RangeMode.AG.simple_init, `RangeMode.AG.vote_build,
      `RangeMode.AG.Scoring.rimWrite, `RangeMode.AG.Scoring.stripWrite,
      `RangeMode.AG.Balloting.run, `RangeMode.AG.ask, `RangeMode.AG.CallState.interpose,
      `RangeMode.AG.Uniform.full, `RangeMode.AG.cleanup, `RangeMode.AG.ReadyIndex.play,
      `RangeMode.RAM.exec, `RangeMode.Machine.Within, `RangeMode.Exact] do
    unless closure.seen.contains n do
      throwError m!"Expected dependency missing: {n}"
  for n in [`RangeMode.AG.uniform_search, `RangeMode.AG.end_to_end,
      `RangeMode.AG.Monitor.Task.compile, `RangeMode.AG.Target, `RangeMode.RAM.Target,
      `RangeMode.Fine.hybrid, `RangeMode.Fine.uniform, `RangeMode.Concrete.benchmark,
      `sorryAx, `Lean.ofReduceBool, `Lean.ofReduceNat] do
    if closure.seen.contains n then
      throwError m!"Unexpected dependency: {n}"
  logInfo m!"Direct constructor and RAM dependency checks passed."
  -- Check every safe, total project declaration, even off the main path.
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let all : CollectAxioms.M (Nat × NameSet) := do
    let mut count := 0
    let mut used : NameSet := {}
    for mod in env.header.moduleNames, data in env.header.moduleData do
      if mod == `Solution || (`RangeMode).isPrefixOf mod then
        for c in data.constants do
          if c.isUnsafe || c.isPartial then continue
          count := count + 1
          for a in ← CollectAxioms.collectAndGet (fun _ _ => none) c.name do
            used := used.insert a
    return (count, used)
  let (count, used) := (all.run env).run' closure
  unless count > 0 do throwError "No project declarations found"
  for ax in used.toList do
    unless allowed.contains ax do throwError m!"Unexpected dependency {ax}"
  logInfo m!"Checked {count} safe, total project declarations. Axioms used {used.toList}"
