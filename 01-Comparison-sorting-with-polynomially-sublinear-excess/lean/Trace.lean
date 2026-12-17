module

import Sorting
meta import Lean
import Lean.DeclarationRange
import Lean.Util.FoldConsts
import Lean.ProjFns

/-!
Trace project constants in the types and values used by the main answer.
Keep generated constants during traversal. When printing named theorems,
omit generated helpers without a source location and structure projections.
This is an index for readers, separate from the proof and its kernel checks.
-/

open Lean in
run_cmd do
  -- A module import alone hides private lemmas and theorem bodies.
  let env ← importModules #[{module := `Sorting}] {} (level := .private)
  withEnv env do
    let mut names : NameMap Name := {}
    let mut entries := 0
    let mut total := 0
    for mod in env.header.moduleNames, data in env.header.moduleData do
      if (`Sorting).isPrefixOf mod then
        for c in data.constants do
          if c.isUnsafe || c.isPartial then continue
          entries := entries + 1
          if !names.contains c.name then total := total + 1
          names := names.insert c.name mod
    let mut seen : NameSet := {}
    let mut modules : NameSet := {}
    let mut queue := #[`ComparisonSorting.live_bound]
    let mut count := 0
    let mut lines : Array String := #[]
    while !queue.isEmpty do
      let n := queue.back!
      queue := queue.pop
      if seen.contains n then continue
      let some mod := names.find? n | continue
      let some c := env.find? n | throwError "Missing project constant {n}"
      seen := seen.insert n
      count := count + 1
      modules := modules.insert mod
      for d in c.getUsedConstantsAsSet.toList do
        if names.contains d then queue := queue.push d
      if c.isTheorem && !env.isProjectionFn n then
        if let some r ← findDeclarationRanges? n then
          lines := lines.push s!"{mod} {r.range.pos.line} {r.range.endPos.line} {n}"
    unless seen.contains `ComparisonSorting.live_bound do throwError "Missing root"
    IO.println s!"Safe, total project entries: {entries} ({total} distinct names)"
    IO.println s!"ComparisonSorting.live_bound: {count} project constants, {modules.toList.length} modules, {lines.size} named theorems"
    IO.println "Module FirstLine LastLine Theorem"
    for line in lines.qsort (· < ·) do IO.println line
