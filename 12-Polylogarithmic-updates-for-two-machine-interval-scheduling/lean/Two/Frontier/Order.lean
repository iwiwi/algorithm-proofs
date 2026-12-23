module
public import Two.Frontier.Public
public import Two.Listing.Size

@[expose] public section

namespace Two

open Machine Cell

/-! External keys are opaque ordered symbols. Natural numbers index a
linear order of symbols in the specification. Their magnitudes never enter
the cost. The comparison program receives no parameters or size bounds. -/

/-- The starting list may be in any order. -/
def Clean (s : List Job) : Prop :=
  (s.map Job.id).Nodup ∧ ∀ j ∈ s, j.l < j.r

def RawLegal (s : List Job) : Request → Prop
  | .erase i => i ∈ s.map Job.id
  | .insert j => j.id ∉ s.map Job.id ∧ j.l < j.r

def TracesFit (n : Nat) (s : List Job) : List Request → Prop
  | [] => s.length ≤ n
  | u :: us => s.length ≤ n ∧ RawLegal s u ∧ TracesFit n (u.apply s) us

def rawJob (j : Job) := pair (sym j.id) (pair (sym j.l) (sym j.r))

def rawList : List Job → Cell
  | [] => nil
  | j :: js => pair (rawJob j) (rawList js)

def rawEdit : Request → Cell
  | .erase i => pair (num 0) (sym i)
  | .insert j => pair (num 1) (rawJob j)

/-- The delivery cost is also scaled by the reference width. -/
def delivery (n len : Nat) := 16 * bits (n+1)^2 * (len + 1)

def Opened (A : Algorithm) (n : Nat) (s : List Job) (z : Cell) (cost : Nat) : Prop :=
  ∃ t, Run (bits (n+1)) A.init (rawList s) z t ∧ cost = delivery n s.length + t

/-- A separate optional call can materialize a maximizing subcollection.
All copies of the answer and the traversal itself are charged. -/
def Listed (A : Algorithm) (s : List Job) (z : Cell) (R answer : Nat) : Prop :=
  ∃ (jobs p : List Job) (t : Nat), Run 2 A.listing z (rawList jobs) t ∧
    p.Perm jobs ∧ p.Sublist s ∧ Feasible jobs ∧ jobs.length = answer ∧
    32*(answer+1) + t ≤ R * listingSize s.length answer

def Counted (A : Algorithm) (n : Nat) (s : List Job) (z : Cell) (R cost : Nat) : Prop :=
  ∃ (answer t : Nat), Run (bits (n+1)) A.report z (num answer) t ∧
    Maximum s answer ∧ cost = delivery n 0 + t ∧ Listed A s z R answer

/-- An edit either returns a new state or exports the entire next active
list to a fresh call of the initializer. Both executions are charged. -/
inductive Edited (A : Algorithm) (n : Nat) (u : Request) (s : List Job)
    (z : Cell) (used : Nat) : Cell → Nat → Nat → Prop where
  | keep : Run (bits (n+1)) A.update (pair z (rawEdit u)) (pair (num 0) y) t →
      Edited A n u s z used y (used + (delivery n 0 + t)) (delivery n 0 + t)
  | renew : Run (bits (n+1)) A.update (pair z (rawEdit u)) (pair (num 1) (rawList jobs)) t →
      jobs.Perm (u.apply s) → Opened A n jobs y b →
      Edited A n u s z used y b (delivery n 0 + t + b)

/-- The space limit includes the old arena, the update and any new arena,
even at a rebuild. Every edit has its own separate report call. -/
def Trace (A : Algorithm) (n R V : Nat) (s : List Job)
    (us : List Request) (z : Cell) (used total : Nat) : Prop :=
  match us with
  | [] => used ≤ V ∧ total = 0
  | u :: rest =>
    ∃ y b w d tail, Edited A n u s z used y b w ∧
      Counted A n (u.apply s) y R d ∧ used + w + d ≤ V ∧ total = w + d + tail ∧
      Trace A n R V (u.apply s) rest y (b+d) tail

end Two
