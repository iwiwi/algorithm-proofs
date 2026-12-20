module

public import Challenge
public import Interval.CensusTheorem

@[expose] public section

/-- The kernel checks the worker against the separate public contract
by definitional equality, with no extra premises or conversion lemma. -/
theorem Scheduling.checked : Scheduling.Statement :=
  @Interval.Live.Engine.Census.scheduler
