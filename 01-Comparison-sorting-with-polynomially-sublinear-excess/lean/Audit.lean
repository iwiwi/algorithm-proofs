module

import Sorting
meta import Lean
import all Lean.Util.CollectAxioms

/-!
Check the dependencies of every safe project declaration, including private
lemmas. Print selected theorem statements separately so hypotheses remain
visible alongside the dependency audit.
-/

open Lean in
run_cmd do
  -- A module import alone hides private lemmas and theorem bodies.
  let env ← importModules #[{module := `Sorting}] {} (level := .private)
  -- Share Lean's dependency cache across the roots while traversing the
  -- actual declaration bodies, without using precomputed axiom lists.
  let (n, used) := CollectAxioms.runM env do
    let mut n : Nat := 0
    let mut used : NameSet := {}
    for mod in env.header.moduleNames, data in env.header.moduleData do
      if (`Sorting).isPrefixOf mod then
        for c in data.constants do
          if c.isUnsafe || c.isPartial then continue
          n := n+1
          for a in ← CollectAxioms.collectAndGet (fun _ _ => none) c.name do
            used := used.insert a
    return (n, used)
  unless n > 0 do throwError "No project declarations were found."
  let ok := #[`propext, `Classical.choice, `Quot.sound]
  for a in used.toList do
    unless ok.contains a do throwError "Unexpected axiom {a}"
  logInfo m!"Checked {n} safe, total project declarations. Axioms used {used.toList}"

#print Sorting.PowerSaving
#check Sorting.Correct.lower
#check Sorting.info_eq
#check Sorting.attained
#check Sorting.S_le
#check Sorting.D_le_n
#check Sorting.Box.separate
#check Sorting.Match.Target.both
#check Sorting.Match.pair
#check Sorting.ContinuousRound.simulate
#check Sorting.insert_power
#check Sorting.D_explicit
#check Sorting.reduction
#check Sorting.Production.power
#print axioms Sorting.reduction
#check Sorting.FreeProduction.power
#check Sorting.Tourney.nominal
#check Sorting.Tourney.targeted
#print axioms Sorting.Tourney.targeted
#check Sorting.Lines.slots
#print axioms Sorting.Lines.slots
#check Sorting.Jitter.star
#print axioms Sorting.Jitter.star
#check Sorting.Jitter.requested
#check Sorting.Tourney.harvest
#check Sorting.Tourney.reverse_harvest
#print axioms Sorting.Tourney.harvest
#check Sorting.Stock.Engine.replenish
#check Sorting.Stock.start
#check Sorting.Supplied.produce
#print axioms Sorting.Supplied.produce
#check Sorting.Direct.supplies
#check Sorting.Span.accelerated
#check Sorting.Supplied.accelerate
#check Sorting.Steady.round
#print axioms Sorting.Steady.round
#check Sorting.Plan.fine_insert
#check Sorting.Fine.rate
#check Sorting.power_saving
#print axioms Sorting.power_saving
#check Sorting.uniform_sort
#check Sorting.uniform_excess
#print axioms Sorting.uniform_excess
#print ComparisonSorting.Question
#check ComparisonSorting.all_n
#check ComparisonSorting.solution
#print axioms ComparisonSorting.all_n
#print axioms ComparisonSorting.solution
#check ComparisonSorting.minimum
#check ComparisonSorting.exact_excess
#check ComparisonSorting.bound
#check ComparisonSorting.Manuscript.bounds
#check ComparisonSorting.Manuscript.main
#check ComparisonSorting.Manuscript.corollary
#print axioms ComparisonSorting.minimum
#print axioms ComparisonSorting.bound
#print axioms ComparisonSorting.Manuscript.main
#print axioms ComparisonSorting.Manuscript.corollary
#check FiniteSorting.minimum
#check FiniteSorting.equivalence
#check FiniteSorting.certificate
#print axioms FiniteSorting.minimum
#print axioms FiniteSorting.equivalence
#print axioms FiniteSorting.certificate
#check Sorting.TwoInsert.pair
#check Sorting.paired
#check Sorting.extend_one
#check ComparisonSorting.insertion_one
#print axioms ComparisonSorting.insertion_one
#check ExactSorting.sound
#check ExactSorting.complete
#check ExactSorting.search_iff
#check ExactSorting.optimal
#check ExactSorting.sort_spec
#check ExactSorting.all_n
#check ExactSorting.optimal_bits
#check ExactSorting.certificate
#print axioms ExactSorting.optimal
#print axioms ExactSorting.all_n
#print axioms ExactSorting.certificate
#check Sorting.Pooling.produce
#print axioms Sorting.Pooling.produce
#check Sorting.Pooling.achieved
#print axioms Sorting.Pooling.achieved
#check Sorting.Pooling.constant_pos
#print axioms Sorting.Pooling.constant_pos
#check ComparisonSorting.power_bound
#print axioms ComparisonSorting.power_bound
#check ComparisonSorting.power_insertion
#print axioms ComparisonSorting.power_insertion
#check Sorting.Pooling.power_excess
#print axioms Sorting.Pooling.power_excess
#check Sorting.Pooling.code_bound
#print axioms Sorting.Pooling.code_bound
#check ComparisonSorting.power_solution
#print axioms ComparisonSorting.power_solution
#check ComparisonSorting.power_extension
#print axioms ComparisonSorting.power_extension
#check FiniteSorting.power_solution
#print axioms FiniteSorting.power_solution
#check Sorting.Live.Board.execute
#print axioms Sorting.Live.Board.execute
#check Sorting.Live.available
#print axioms Sorting.Live.available
#check Sorting.Live.bound
#print axioms Sorting.Live.bound
#check Sorting.Live.excess
#print axioms Sorting.Live.excess
#check ComparisonSorting.live_bound
#print axioms ComparisonSorting.live_bound
#check ComparisonSorting.live_insertion
#print axioms ComparisonSorting.live_insertion
#check ComparisonSorting.live_solution
#print axioms ComparisonSorting.live_solution
#check ComparisonSorting.live_extension
#print axioms ComparisonSorting.live_extension
#check ExactSorting.live_bound
#print axioms ExactSorting.live_bound
#check ExactSorting.live_code
#print axioms ExactSorting.live_code
#check FiniteSorting.live_solution
#print axioms FiniteSorting.live_solution
