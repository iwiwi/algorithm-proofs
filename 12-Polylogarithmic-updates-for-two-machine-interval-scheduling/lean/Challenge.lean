module
@[expose] public section

/-! # Dynamic interval scheduling on two machines

Fixed programs return the optimum count and can list that many jobs.
They receive no bound or future inputs. Space counts all work in an
arena until retirement. -/
namespace Two
namespace Ordered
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
/-- Partition into two lists. Each finish is at most every later start on that machine. -/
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
end Ordered

/-- Output-sensitive listing scale for a selected occurrences out of s live jobs. -/
def listingSize (s a : Nat) := 1 + a * ((s/(a+1)).log2 + 1)

namespace Machine
/-- An upper estimate for signed binary length. -/
def bits (z : Int) : Nat := 2 + z.natAbs.log2
/-- Fixed arithmetic operations. Division and remainder are Euclidean. -/
inductive Op where
  | add | sub | mul | div | rem | le
  deriving DecidableEq
/-- Signed integer operations. Comparisons yield a numerical bit. -/
def Op.act : Op → Int → Int → Int
  | .add, a, b => a+b | .sub, a, b => a-b | .mul, a, b => a*b
  | .div, a, b => a/b | .rem, a, b => a%b
  | .le, a, b => if a ≤ b then 1 else 0

/-- First-order programs take one value and return one. Branch tests are
numerical. The body of a loop emits a continuation bit paired with its result. -/
inductive Code where
  | copy | nil | lit (z : Int) | left | right | null | order
  | math (op : Op) | empty | get | set | seek (rev : Bool)
  | both (f g : Code) | seq (f g : Code)
  | branch (test yes no : Code) | loop (body : Code)
  | path (test done child combine : Code)
  | fork (test done children combine : Code)
end Machine

open Machine
/-- Four finite programs independent of all inputs and bounds. -/
structure Algorithm where
  init : Code
  update : Code
  report : Code
  listing : Code

namespace RAM
/-- A key, the bits on its trie path and a shared value. -/
structure Entry (α : Type) where
  index : Int
  path : List Bool
  value : α
/-- A persistent binary trie with pointers to both extreme entries. -/
inductive Trie (α : Type) where
  | vacant | tip (e : Entry α)
  | node (l r : Trie α) (lo hi : Option (Entry α))
/-- Immutable records. Copying and selecting components use pointers. -/
inductive Datum (α : Type) where
  | nil | num (z : Int)
  /-- An opaque symbol. It can only be compared. -/
  | sym (key : α)
  | pair (a b : Datum α)
  | dict (t : Trie (Datum α))
/-- Write the length in unary and then the remaining binary digits.
The second argument is read from low to high bits. -/
def digits : Nat → Nat → List Bool → List Bool
  | 0, _, tail => false :: tail
  | k+1, n, tail => true :: digits k (n/2) (decide (n%2 = 1) :: tail)
/-- Code the positive integer n, omitting its leading binary one. -/
def block (n : Nat) := digits n.log2 n []
/-- A prefix-free order on signed keys. Complement all negative digits. -/
def key : Int → List Bool
  | .ofNat n => true :: block (n+1)
  | .negSucc n => false :: (block (n+1)).map Bool.not

namespace Trie
variable {α : Type}
/-- Prefer the first occupied entry. -/
def pick (a b : Option α) := match a with | none => b | some _ => a
/-- Select the smallest or largest entry. -/
def endAt (d : Bool) : Trie α → Option (Entry α)
  | .vacant => none
  | .tip e => some e
  | .node _ _ lo hi => if d then hi else lo
/-- Recompute extrema when making a node. -/
def join (l r : Trie α) : Trie α :=
  .node l r (pick (endAt false l) (endAt false r)) (pick (endAt true r) (endAt true l))
/-- Take a trie edge, continuing through missing nodes as vacant. -/
def child (d : Bool) : Trie α → Trie α
  | .node l r _ _ => if d then r else l
  | _ => .vacant
/-- Read an entry at the current node. -/
def here : Trie α → Option (Entry α)
  | .tip e => some e
  | _ => none
/-- The second component counts the nodes visited or built. -/
def read (t : Trie α) : List Bool → Option (Entry α) × Nat
  | [] => (t.here, 1)
  | b::p =>
    let u := read (t.child b) p
    (u.1, u.2+1)
/-- Update a path, counting every visit including the terminal. -/
def write (t : Trie α) (v : Option (Entry α)) : List Bool → Trie α × Nat
  | [] => (match v with | some e => .tip e | none => .vacant, 1)
  | b::p =>
    let u := write (t.child b) v p
    let a := t.child (!b)
    (if b then join a u.1 else join u.1 a, u.2+1)
/-- Search up from a lower bound or down from an upper bound. -/
def next (d : Bool) (t : Trie α) : List Bool → Option (Entry α) × Nat
  | [] => (t.here, 1)
  | b::p =>
    let u := next d (t.child b) p
    (if b = d then pick u.1 ((t.child (!d)).endAt d) else u.1, u.2+1)
/-- Compare to the far bound, charging only the common prefix and one. -/
def ordered (d : Bool) : List Bool → List Bool → Bool × Nat
  | [], [] => (true, 1)
  | a::p, b::q =>
    if a = b then
      let u := ordered d p q
      (u.1, u.2+1)
    else (decide (a = d), 1)
  | _, _ => (false, 1)
end Trie

variable {α : Type}
/-- Read at a signed key, allowing eight units per bit for its path. -/
def get (t : Trie (Datum α)) (k : Int) : Datum α × Nat :=
  let u := t.read (key k)
  (match u.1 with | none => .nil | some e => e.value, 8 * bits k + u.2)
/-- Write at a signed key, with nil denoting deletion. -/
def set (t : Trie (Datum α)) (k : Int) (v : Datum α) : Datum α × Nat :=
  let p := key k
  let e := match v with | .nil => none | _ => some (Entry.mk k p v)
  let u := t.write e p
  (.dict u.1, 8 * bits k + u.2)
/-- Inclusive successor or predecessor inside a closed range. -/
def seek (d : Bool) (t : Trie (Datum α)) (l r : Int) : Datum α × Nat :=
  let a := Trie.next d t (key (if d then r else l))
  let w := 8 * (bits l + bits r) + a.2
  match a.1 with
  | none => (.nil, w)
  | some e =>
    let b := Trie.ordered d e.path (key (if d then l else r))
    (if b.1 then .num e.index else .nil, w + b.2)

/-- Price for a total of b operand digits and a positive word width.
At width one this is the full square, even for addition and comparisons. -/
def arithmetic (width b : Nat) := max b (b^2/width)

/-- Execution and work. Costs include arithmetic on both operands, allocation,
trie operations and control flow. A branch executes only the selected arm. -/
inductive Executes {α : Type} [LE α] [DecidableLE α] (width : Nat) : Code → Datum α → Datum α → Nat → Prop where
  | copy : Executes width .copy a a 1
  | nil : Executes width .nil a .nil 1
  | lit : Executes width (.lit z) a (.num z) (bits z)
  | left : Executes width .left (.pair a b) a 1
  | right : Executes width .right (.pair a b) b 1
  | nullYes : Executes width .null .nil (.num 1) 1
  | nullNo : a ≠ .nil → Executes width .null a (.num 0) 1
  | order : Executes width .order (.pair (.sym x) (.sym y)) (.num (if x ≤ y then 1 else 0)) 1
  | math : Executes width (.math op) (.pair (.num x) (.num y)) (.num (op.act x y)) (arithmetic width (bits x + bits y))
  | empty : Executes width .empty a (.dict .vacant) 1
  | get : Executes width .get (.pair (.dict d) (.num x)) (RAM.get d x).1 (RAM.get d x).2
  | set : Executes width .set (.pair (.dict d) (.pair (.num x) v)) (RAM.set d x v).1 (RAM.set d x v).2
  | seek : Executes width (.seek rev) (.pair (.dict d) (.pair (.num l) (.num r)))
      (RAM.seek rev d l r).1 (RAM.seek rev d l r).2
  | both : Executes width f a x i → Executes width g a y j → Executes width (.both f g) a (.pair x y) (i+j+1)
  | seq : Executes width f a x i → Executes width g x y j → Executes width (.seq f g) a y (i+j+1)
  | yes : Executes width t a (.num 1) i → Executes width f a x j → Executes width (.branch t f g) a x (i+j+1)
  | no : Executes width t a (.num 0) i → Executes width g a x j → Executes width (.branch t f g) a x (i+j+1)
  | stop : Executes width f a (.pair (.num 0) x) i → Executes width (.loop f) a x (i+1)
  | more : Executes width f a (.pair (.num 1) x) i → Executes width (.loop f) x y j → Executes width (.loop f) a y (i+j+1)
  | pathDone : Executes width t a (.num 0) i → Executes width f a z j → Executes width (.path t f c g) a z (i+j+1)
  | pathStep : Executes width t a (.num 1) i → Executes width c a b j → Executes width (.path t f c g) b x k →
      Executes width g (.pair a x) z l → Executes width (.path t f c g) a z (i+j+l+1+k)
  | forkDone : Executes width t a (.num 0) i → Executes width f a z j → Executes width (.fork t f c g) a z (i+j+1)
  | forkStep : Executes width t a (.num 1) i → Executes width c a (.pair b d) j →
      Executes width (.fork t f c g) b x k → Executes width (.fork t f c g) d y m →
      Executes width g (.pair a (.pair x y)) z l → Executes width (.fork t f c g) a z (i+j+l+1+k+m)
/-- One slot per opaque symbol, tag, pointer or output digit, with slack. -/
def delivery (n len : Nat) := 16 * bits (n+1) * (len + 1)
end RAM

namespace Ordered
variable {α : Type} [LE α] [LT α] [DecidableLE α] [DecidableLT α] [DecidableEq α]
open Machine RAM RAM.Datum
/-- Encode a handle and its two endpoints as symbols. -/
def rawJob (j : Job α) := pair (sym j.id) (pair (sym j.l) (sym j.r))
/-- Initializer input, terminated by nil. -/
def rawList : List (Job α) → Datum α
  | [] => nil
  | j :: js => pair (rawJob j) (rawList js)
/-- An insert carries a job, an erasure just a handle. -/
def rawEdit (u : Request α) : Datum α :=
  u.casesOn (fun j => pair (num 1) (rawJob j)) (fun i => pair (num 0) (sym i))
/-- Initialize, charging both delivery and execution. -/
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

/-- Initialization includes its report. The coefficient k and listing constant C
cover every legal history and price. At width L the update exponent is eight.
A list costs at most C times listingSize. -/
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
end Ordered

/-- Feasibility equals partitionability into two schedules. -/
theorem two_machines {α : Type} [LE α] [LT α] [DecidableLE α] [DecidableLT α]
    [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
    (p : List (Ordered.Job α)) (valid : ∀ j ∈ p, j.l < j.r) :
    Ordered.Feasible p ↔ Ordered.Scheduled p := by sorry

/-- Results and charges of actual program runs are unique. -/
theorem execution_unique {α : Type} [LE α] [DecidableLE α]
    {p : Machine.Code} {a x y : RAM.Datum α} {s t width : Nat}
    (u : RAM.Executes width p a x s) (v : RAM.Executes width p a y t) : x = y ∧ s = t := by sorry

/-- A uniform deterministic algorithm with polylogarithmic amortized update time. -/
theorem dynamic_two_machines :
    ∃ A k C, ∀ (α : Type) [LE α] [LT α] [DecidableLE α] [DecidableLT α] [DecidableEq α]
      [Std.IsLinearOrder α] [Std.LawfulOrderLT α], Ordered.SchedulesOnline α A k C := by sorry
end Two
