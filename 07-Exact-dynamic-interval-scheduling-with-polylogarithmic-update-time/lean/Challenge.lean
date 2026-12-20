module

public import Interval.CensusCall

@[expose] public section

/-! A separate statement of the public contract, in the shared machine
vocabulary. This file does not import CensusTheorem. The predicates for
the reference multiset, storage histories and actual measurements can
be inspected in the modules listed in README.md. -/

open Interval Interval.Live Interval.Live.Engine

namespace Scheduling

/-- The input consists of positive spans and a stream naming live handles.
The capacity is a bound on the number simultaneously live, independent
of the number of requests. The two charges include final disposal. -/
def Statement : Prop :=
  ∀ {D : Domain} (n : Nat) (hn : 0 < n)
    (initial : List (Online.Span D)) (changes : List (Online.Request D)),
    initial.length ≤ n →
    Online.Admissible n (Online.initial initial) (Online.initPool initial) changes →
    let params := Eval.byCapacity n hn
    let narrow := Registers.canonical n hn
    let jobs := Online.initial initial
    let first := Online.start params initial
    let shell := Engine.Format.labeling initial.length
    let bill := Online.usage params first changes
    let counts := Engine.Format.totals params (.start jobs) first shell changes
    let C := 32 * 4096 * 10^18
    let L := n.log2 + 2
    jobs.map Job.key = List.range initial.length ∧
    jobs.map (Online.endpoints (τ := D)) = initial ∧
    Online.Checks params jobs first changes ∧
    Engine.Format.Trace params narrow (.start jobs) first shell changes ∧
    Census.History params narrow (.start jobs) first shell changes ∧
    Engine.Format.Representation D ∧ Engine.Format.Fields params first changes ∧
    Layout.Fixed n ∧ Registers.Arithmetic (Registers.scale params narrow) ∧
    Registers.span n < 2 ^ Registers.bits n ∧
    counts.acquired = counts.released + bill.disposal ∧
    counts.steps + 2 * counts.acquired = bill.work + bill.disposal ∧
    bill.work + bill.disposal ≤ C * L * (initial.length + 1) +
      C * L^3 * changes.length + (2 * initial.length + 3) + 4 * changes.length ∧
    bill.peak ≤ 8 * C * n

end Scheduling
