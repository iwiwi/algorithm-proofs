module

public import Two.Frontier.Order

@[expose] public section

namespace Two

open Machine

/-- A uniform deterministic online bound in the comparison model.
Take n to be the maximum number active. The report instruction is one projection. The delivery
charge includes copying its result out of the data structure. The first
report is also included in the initialization bound. -/
def SchedulesOnline (A : Algorithm) (k C : Nat) : Prop :=
  A.report = .right ∧
  ∀ (n : Nat) (s : List Job) (us : List Request),
    Clean s → TracesFit n s us →
    let factor := k * (bits (n+1))^9
    ∃ z b d t, Opened A n s z b ∧ Counted A n s z C d ∧
      b+d ≤ k * (bits (n+1))^6 * (s.length+1) ∧
      Trace A n C (factor*(n+1)) s us z (b+d) t ∧
      b+d+t ≤ k * (bits (n+1))^6 * (s.length+1) + factor*us.length

end Two
