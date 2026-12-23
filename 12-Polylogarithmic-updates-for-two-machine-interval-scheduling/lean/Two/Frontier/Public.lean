module
public import Two.Machine

@[expose] public section

namespace Two

open Machine Cell

/-- A legal starting collection. The identifiers are distinct among live
jobs. Times and identifiers fit in the supplied positive universe P. -/
def Active (P : Int) (s : List Job) : Prop :=
  (s.map Job.id).Nodup ∧
    ∀ j ∈ s, (j.id : Int) < P ∧ j.l < j.r ∧ (j.r : Int) < P

/-- Delete by handle alone. An insertion may reuse a deleted handle. -/
inductive Request where
  | insert (j : Job)
  | erase (id : Nat)

/-- The reference update acts directly on the list of current occurrences. -/
def Request.apply (u : Request) (s : List Job) : List Job :=
  match u with
  | .insert j => j :: s
  | .erase i => s.filter fun j => decide (j.id ≠ i)

/-- Insertion needs a fresh handle and a positive-length valid interval.
An erasure must name a live handle. -/
def Allowed (P : Int) (s : List Job) : Request → Prop
  | .insert j => j.id ∉ s.map Job.id ∧ (j.id : Int) < P ∧ j.l < j.r ∧ (j.r : Int) < P
  | .erase i => i ∈ s.map Job.id

/-- Four finite programs independent of all input parameters. The
input for each call is one explicitly specified value. -/
structure Algorithm where
  init : Code
  update : Code
  report : Code
  listing : Code

end Two
