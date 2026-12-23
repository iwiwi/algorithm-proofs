module

public import Two.Physical

@[expose] public section

namespace Two.Ordered

/-- One occurrence of a half-open interval with its current handle. -/
structure Job (α : Type) where
  id : α
  l : α
  r : α

variable {α : Type} [LE α] [LT α] [DecidableLE α] [DecidableLT α] [DecidableEq α]

/-- Number of occurrences covering a time. -/
def depth (p : List (Job α)) (t : α) : Nat :=
  p.countP fun j => decide (j.l ≤ t ∧ t < j.r)

/-- At most two selected occurrences cover any time. -/
def Feasible (p : List (Job α)) : Prop := ∀ t, depth p t ≤ 2

/-- The occurrences can be listed in execution order on two machines.
The finish of each earlier job is at most the start of each later one. -/
def Scheduled (p : List (Job α)) : Prop :=
  ∃ a b, p.Perm (a ++ b) ∧ a.Pairwise (fun i j => i.r ≤ j.l) ∧
    b.Pairwise (fun i j => i.r ≤ j.l)

/-- The bound is attained by a sublist and holds for every feasible sublist. -/
def Maximum (p : List (Job α)) (k : Nat) : Prop :=
  (∃ s, s.Sublist p ∧ Feasible s ∧ s.length = k) ∧
  ∀ s, s.Sublist p → Feasible s → s.length ≤ k

/-- Delete by handle alone. An insertion may reuse a deleted handle. -/
inductive Request (α : Type) where
  | insert (j : Job α)
  | erase (id : α)

/-- The reference update acts directly on the list of current occurrences. -/
def Request.apply (u : Request α) (s : List (Job α)) : List (Job α) :=
  match u with
  | .insert j => j :: s
  | .erase i => s.filter fun j => decide (j.id ≠ i)

/-- A well-formed initial collection, in any order. -/
def Clean (s : List (Job α)) : Prop :=
  (s.map Job.id).Nodup ∧ ∀ j ∈ s, j.l < j.r

/-- Delete a live handle or add a valid job with a free handle. -/
def RawLegal (s : List (Job α)) : Request α → Prop
  | .erase i => i ∈ s.map Job.id
  | .insert j => j.id ∉ s.map Job.id ∧ j.l < j.r

/-- Legality and the active size bound hold at every prefix. -/
def TracesFit (n : Nat) (s : List (Job α)) : List (Request α) → Prop
  | [] => s.length ≤ n
  | u :: us => s.length ≤ n ∧ RawLegal s u ∧ TracesFit n (u.apply s) us

open Machine RAM RAM.Datum

def rawJob (j : Job α) := pair (sym j.id) (pair (sym j.l) (sym j.r))

def rawList : List (Job α) → Datum α
  | [] => nil
  | j :: js => pair (rawJob j) (rawList js)

def rawEdit (u : Request α) : Datum α :=
  u.casesOn (fun j => pair (num 1) (rawJob j)) (fun i => pair (num 0) (sym i))

def Opened (width : Nat) (A : Algorithm) (n : Nat) (s : List (Job α)) (z : Datum α) (cost : Nat) : Prop :=
  ∃ t, Executes width A.init (rawList s) z t ∧ cost = RAM.delivery n s.length + t

/-- Optional listing runs in separate scratch space. Its charge includes
32 units per output record and 32 for the list terminator. -/
def Listed (width : Nat) (A : Algorithm) (s : List (Job α)) (z : Datum α) (R answer : Nat) : Prop :=
  ∃ (jobs p : List (Job α)) (t : Nat), Executes width A.listing z (rawList jobs) t ∧
    p.Perm jobs ∧ p.Sublist s ∧ Feasible jobs ∧ jobs.length = answer ∧
    32*(answer+1) + t ≤ R * listingSize s.length answer

/-- The count takes one instruction. Listing is available at this same state. -/
def Counted (width : Nat) (A : Algorithm) (n : Nat) (s : List (Job α)) (z : Datum α) (R cost : Nat) : Prop :=
  ∃ answer : Nat, Executes width A.report z (num answer) 1 ∧ Maximum s answer ∧
    cost = RAM.delivery n 0 + 1 ∧ Listed width A s z R answer

/-- An edit either returns a new state or exports the entire next active
list to a fresh call of the initializer. Both executions are charged. -/
inductive Edited (width : Nat) (A : Algorithm) (n : Nat) (u : Request α) (s : List (Job α))
    (z : Datum α) (used : Nat) : Datum α → Nat → Nat → Prop where
  | keep : Executes width A.update (pair z (rawEdit u)) (pair (num 0) y) t →
      Edited width A n u s z used y (used + (RAM.delivery n 0 + t)) (RAM.delivery n 0 + t)
  | renew : Executes width A.update (pair z (rawEdit u)) (pair (num 1) (rawList jobs)) t →
      jobs.Perm (u.apply s) → Opened width A n jobs y b →
      Edited width A n u s z used y b (RAM.delivery n 0 + t + b)

/-- The space limit includes the old arena, the update and any new arena,
even at a rebuild. Every edit has its own separate report call. -/
def Trace (width : Nat) (A : Algorithm) (n R V : Nat) (s : List (Job α))
    (us : List (Request α)) (z : Datum α) (used total : Nat) : Prop :=
  match us with
  | u :: rest =>
    ∃ y b w d tail, Edited width A n u s z used y b w ∧
      Counted width A n (u.apply s) y R d ∧ used + w + d ≤ V ∧ total = w + d + tail ∧
      Trace width A n R V (u.apply s) rest y (b+d) tail
  | [] => used ≤ V ∧ total = 0

/-- The two constants are uniform over the alphabet and every legal history.
The report instruction is one projection. Delivery includes copying the
result out. The first report belongs to the initialization bound. -/
def SchedulesOnline (α : Type) [LE α] [LT α] [DecidableLE α] [DecidableLT α] [DecidableEq α]
    (A : Algorithm) (k C : Nat) : Prop :=
  A.report = .right ∧
  ∀ (n : Nat) (s : List (Job α)) (us : List (Request α)),
    Clean s → TracesFit n s us → ∀ width : Nat, 1 ≤ width → width ≤ bits (n+1) →
    let factor := k * (bits (n+1))^9
    ∃ z b d t, Opened width A n s z b ∧ Counted width A n s z C d ∧
      width*(b+d) ≤ k * (bits (n+1))^6 * (s.length+1) ∧
      Trace width A n C (factor*(n+1)/width) s us z (b+d) t ∧
      width*(b+d+t) ≤ k * (bits (n+1))^6 * (s.length+1) + factor*us.length

end Two.Ordered
