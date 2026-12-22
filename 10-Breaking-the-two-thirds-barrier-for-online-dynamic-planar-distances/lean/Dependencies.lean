module
import Lean

/- Audit a project import against a separate environment containing only Init and Std.
   This driver is local verification tooling. No proof imports this file. -/
open Lean

def goalName := `Planar.SCPU.Heap.exact_distances

def milestones : Array Name := #[
  `Planar.QArtificial.answer,
  `Planar.QCircuit.Layout.Ticket.exists_short,
  `Planar.QPiece.Frontier.local_bound,
  `Planar.SCPU.Ctx.Given.drawn,
  `Planar.SCPU.Ctx.Given.plan,
  `Planar.SCPU.Ctx.packedWindow,
  `Planar.SCPU.Ctx.solve,
  `Planar.SCPU.Deck.exact,
  `Planar.SCPU.Ctx.Rooted.meets,
  `Planar.RAlert.detect,
  `Planar.RAlert.deletion,
  `Planar.SCPU.Shore.amortized,
  `Planar.SCPU.Ctx.Offers.recover,
  `Planar.SCPU.Profile.step_bound,
  `Planar.SCPU.Ctx.Rising.update,
  `Planar.SCPU.Overlay.exact_at,
  `Planar.SCPU.Ctx.Combined.lookup,
  `Planar.SCPU.Amend.amortized,
  `Planar.SCPU.Ctx.Changing.next,
  `Planar.SCPU.Assignment.amortized,
  `Planar.SCPU.Ctx.Replacing.run,
  `Planar.SCPU.Ctx.Serving.ask,
  `Planar.SCPU.Ctx.Modest.version,
  `Planar.SCPU.uniform,
  `Planar.SCPU.Heap.realize,
  `Planar.SCPU.Heap.Trace.eval,
  `Planar.SCPU.Heap.SafeCall.finite,
  `Planar.SCPU.Heap.Scheme.service,
  `Planar.SCPU.Heap.Service.correct,
  `Planar.SCPU.Heap.online_exact,
  goalName]

def inspectClosure (decls : Std.HashMap Name ConstantInfo) (base : Environment) :
    IO (Std.HashSet Name) := do
  let mut stack := #[goalName]
  let mut seen : Std.HashSet Name := {goalName}
  let mut thms := 0
  for _ in [0:decls.size+1] do
    if stack.isEmpty then break
    let n := stack.back!
    stack := stack.pop
    let some ci := decls[n]? | throw (IO.userError s!"missing {n}")
    if ci.isUnsafe || ci.isPartial then throw (IO.userError s!"invalid dependency {n}")
    if let .thmInfo _ := ci then thms := thms+1
    for d in ci.getUsedConstantsAsSet do
      if !seen.contains d then
        if decls.contains d then
          stack := stack.push d
          seen := seen.insert d
        else if !(base.contains d) then
          throw (IO.userError s!"unknown dependency {d}")
  unless stack.isEmpty do throw (IO.userError "unprocessed dependency")
  IO.println s!"{goalName} transitive project references including root: {seen.size}, theorem constants: {thms}"
  return seen

public def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Init},{module := `Std}] {} 0
  let source ← importModules #[{module := `Planar}] {} 0
  unless base.header.trustLevel == 0 && !(base.contains goalName) do
    throw (IO.userError "incorrect base")
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut count := 0
  for mod in source.header.modules, data in source.header.moduleData do
    if (`Planar).isPrefixOf mod.module then
      count := count+1
      for ci in data.constants do
        if let .axiomInfo _ := ci then throw (IO.userError s!"unexpected axiom {ci.name}")
        if !base.contains ci.name then decls := decls.insert ci.name ci
  let all := decls.toList.filter fun p => !p.2.isUnsafe && !p.2.isPartial
  IO.println s!"{count} project modules including root, {all.length} replayable constants"
  for (n,ci) in decls.toList do
    if ci.isUnsafe || ci.isPartial then
      let recursion := !ci.isUnsafe && ci.isPartial && n.toString.endsWith "._unsafe_rec"
      let ctor := ci.isUnsafe && !ci.isPartial && n.toString.endsWith ".ctorIdx._impl"
      unless recursion || ctor do throw (IO.userError s!"unexpected compiler helper {n}")
  let seen ← inspectClosure decls base
  for n in milestones do
    unless seen.contains n do throw (IO.userError s!"milestone missing from references: {n}")
    IO.println s!"used {n}"
  -- Keep the checked declarations but start a fresh elaborator name
  -- trie for each module. Different files can repeat private names.
  IO.println s!"Compiler-generated recursion and constructor-index helpers outside the closure: {decls.size-all.length}"
  let mut out := base
  for mod in source.header.modules, data in source.header.moduleData do
    if (`Planar).isPrefixOf mod.module then
      let mut group : Std.HashMap Name ConstantInfo := {}
      for ci in data.constants do
        if let some prior := out.toKernelEnv.find? ci.name then
          unless prior.type == ci.type do throw (IO.userError s!"incompatible duplicate {ci.name}")
        else
          group := group.insert ci.name ci
      let checked ← out.toKernelEnv.replay group
      out := Environment.ofKernelEnv checked
  let mut verified : Std.HashMap Name ConstantInfo := {}
  for (n, ci) in all do
    let some cert := out.toKernelEnv.find? n | throw (IO.userError s!"missing after replay: {n}")
    unless cert.type == ci.type do throw (IO.userError s!"inconsistent type {n}")
    verified := verified.insert n cert
  IO.println "Checking references in the replayed kernel environment."
  let actual ← inspectClosure verified base
  unless actual.size == seen.size && seen.toList.all actual.contains do
    throw (IO.userError "references changed after replay")
  unless (out.toKernelEnv.find? goalName).isSome && out.header.trustLevel == 0 do
    throw (IO.userError "missing goal or wrong trust level")
  unless (out.toKernelEnv.find? goalName).map (·.type) == (source.find? goalName).map (·.type) do
    throw (IO.userError "type changed")
  IO.println s!"Kernel replay on Init and Std passed for {all.length} constants."
