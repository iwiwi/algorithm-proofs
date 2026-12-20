import Lean
import RangeMode

/- Supplementary dependency inspection. Only the project theorem and
the definitions it uses matter to the kernel proof. -/
open Lean

run_cmd do
  let env ← getEnv
  let (_, closure) := ((CollectAxioms.collect `RangeMode.AG.range_mode).run env).run {}
  let names := closure.visited.toList
  let project := names.filter (fun n => (`RangeMode).isPrefixOf n)
  logInfo m!"range_mode reaches {project.length} constants with the RangeMode prefix"
  for n in [`RangeMode.AG.ordinary_online, `RangeMode.AG.ordinary_assembler,
      `RangeMode.AG.Assembler.direct, `RangeMode.AG.simple_init, `RangeMode.AG.vote_build,
      `RangeMode.AG.Scoring.rimWrite, `RangeMode.AG.Scoring.stripWrite,
      `RangeMode.AG.Balloting.run, `RangeMode.AG.ask, `RangeMode.AG.CallState.interpose,
      `RangeMode.AG.Uniform.full, `RangeMode.AG.cleanup, `RangeMode.AG.ReadyIndex.play,
      `RangeMode.RAM.exec, `RangeMode.Machine.Within, `RangeMode.Exact] do
    unless closure.visited.contains n do
      throwError m!"Expected dependency missing: {n}"
  for n in [`RangeMode.AG.uniform_search, `RangeMode.AG.end_to_end,
      `RangeMode.AG.Monitor.Task.compile, `RangeMode.AG.Target, `RangeMode.RAM.Target,
      `RangeMode.Fine.hybrid, `RangeMode.Fine.uniform, `RangeMode.Concrete.benchmark,
      `sorryAx, `Lean.ofReduceBool, `Lean.ofReduceNat] do
    if closure.visited.contains n then
      throwError m!"Unexpected dependency: {n}"
  logInfo m!"Direct constructor and RAM dependency checks passed."
