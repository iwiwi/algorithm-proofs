module
public import Two.Execution
public import Two.Frontier.Order

@[expose] public section
namespace Two.RAM

open Machine Datum

def rawJob (j : Job) := pair (sym j.id) (pair (sym j.l) (sym j.r))

def rawList : List Job → Value
  | [] => nil
  | j :: js => pair (rawJob j) (rawList js)

def rawEdit (u : Request) : Value :=
  u.casesOn (fun j => pair (num 1) (rawJob j)) (fun i => pair (num 0) (sym i))

/-- One slot per opaque symbol, tag, pointer or output digit, with slack. -/
def delivery (n len : Nat) := 16 * bits (n+1) * (len + 1)

def Opened (width : Nat) (A : Algorithm) (n : Nat) (s : List Job) (z : Value) (cost : Nat) : Prop :=
  ∃ t, Run width A.init (rawList s) z t ∧ cost = delivery n s.length + t

/-- Optional listing runs in separate scratch space. Its charge includes
copying the full list of occurrences to the caller. -/
def Listed (width : Nat) (A : Algorithm) (s : List Job) (z : Value) (R answer : Nat) : Prop :=
  ∃ (jobs p : List Job) (t : Nat), Run width A.listing z (rawList jobs) t ∧
    p.Perm jobs ∧ p.Sublist s ∧ Feasible jobs ∧ jobs.length = answer ∧
    32*(answer+1) + t ≤ R * listingSize s.length answer

/-- The count takes one instruction. Listing is available at this same state. -/
def Counted (width : Nat) (A : Algorithm) (n : Nat) (s : List Job) (z : Value) (R cost : Nat) : Prop :=
  ∃ answer : Nat, Run width A.report z (num answer) 1 ∧ Maximum s answer ∧
    cost = delivery n 0 + 1 ∧ Listed width A s z R answer

/-- An edit either returns a new state or exports the entire next active
list to a fresh call of the initializer. Both executions are charged. -/
inductive Edited (width : Nat) (A : Algorithm) (n : Nat) (u : Request) (s : List Job)
    (z : Value) (used : Nat) : Value → Nat → Nat → Prop where
  | keep : Run width A.update (pair z (rawEdit u)) (pair (num 0) y) t →
      Edited width A n u s z used y (used + (delivery n 0 + t)) (delivery n 0 + t)
  | renew : Run width A.update (pair z (rawEdit u)) (pair (num 1) (rawList jobs)) t →
      jobs.Perm (u.apply s) → Opened width A n jobs y b →
      Edited width A n u s z used y b (delivery n 0 + t + b)

/-- The space limit includes the old arena, the update and any new arena,
even at a rebuild. Every edit has its own separate report call. -/
def Trace (width : Nat) (A : Algorithm) (n R V : Nat) (s : List Job)
    (us : List Request) (z : Value) (used total : Nat) : Prop :=
  match us with
  | u :: rest =>
    ∃ y b w d tail, Edited width A n u s z used y b w ∧
      Counted width A n (u.apply s) y R d ∧ used + w + d ≤ V ∧ total = w + d + tail ∧
      Trace width A n R V (u.apply s) rest y (b+d) tail
  | [] => used ≤ V ∧ total = 0

/-- A uniform deterministic online bound in the comparison model.
Take n to be the maximum number active. The report instruction is one projection. The delivery
charge includes copying its result out of the data structure. The first
report is also included in the initialization bound. -/
def SchedulesOnline (A : Algorithm) (k C : Nat) : Prop :=
  A.report = .right ∧
  ∀ (n : Nat) (s : List Job) (us : List Request),
    Clean s → TracesFit n s us → ∀ width : Nat, 1 ≤ width → width ≤ bits (n+1) →
    let factor := k * (bits (n+1))^9
    ∃ z b d t, Opened width A n s z b ∧ Counted width A n s z C d ∧
      width*(b+d) ≤ k * (bits (n+1))^6 * (s.length+1) ∧
      Trace width A n C (factor*(n+1)/width) s us z (b+d) t ∧
      width*(b+d+t) ≤ k * (bits (n+1))^6 * (s.length+1) + factor*us.length

end Two.RAM
