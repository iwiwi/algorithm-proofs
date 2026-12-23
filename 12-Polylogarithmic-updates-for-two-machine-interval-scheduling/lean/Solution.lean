module

public import Two.Driver
public import Two.Block
public import Two.Frontier.OneErase

@[expose] public section

namespace Two

/-- Feasibility equals partitionability into two schedules. -/
theorem two_machines {α : Type} [LE α] [LT α] [DecidableLE α] [DecidableLT α]
    [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
    (p : List (Ordered.Job α)) (valid : ∀ j ∈ p, j.l < j.r) :
    Ordered.Feasible p ↔ Ordered.Scheduled p :=
  Ordered.chronological p valid

/-- Results and charges of actual program runs are unique. -/
theorem execution_unique {α : Type} [LE α] [DecidableLE α]
    {p : Machine.Code} {a x y : RAM.Datum α} {s t width : Nat}
    (u : RAM.Executes width p a x s) (v : RAM.Executes width p a y t) : x = y ∧ s = t :=
  RAM.Executes.unique u v

/-- A uniform deterministic algorithm with polylogarithmic amortized update time. -/
theorem dynamic_two_machines :
    ∃ A k C, ∀ (α : Type) [LE α] [LT α] [DecidableLE α] [DecidableLT α] [DecidableEq α]
      [Std.IsLinearOrder α] [Std.LawfulOrderLT α], Ordered.SchedulesOnline α A k C :=
  ⟨scheduler,Ordered.implemented⟩

end Two
