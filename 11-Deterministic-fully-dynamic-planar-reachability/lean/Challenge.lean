module
public import Std

@[expose] public section
/-!
# Fully dynamic planar reachability in deterministic Õ(n^(5/8)) time

Theorem 1.1 of the accompanying paper, with the machine and accounting of
Section 2. All vertices are labeled. The only information provided to the
machine is the initial list of arcs, the vertex count and one command at a
time. The planarity promise constrains the history and supplies no drawing.
-/

namespace Reach.Model
/-- Arithmetic and bit operations on unsigned words, with semantics given by `calculate`. -/
inductive BOp | plus | minus | times | div | mod | band | bor | bxor
/-- One unit-cost instruction. Registers are addressed memory cells. Read and
write use an indirect address. Arithmetic uses two source registers. The unsigned
comparison jumps to one of two instruction indices. Halt counts as one step. -/
inductive Ins
  | const (dst value : Nat)
  | read (dst ptr : Nat)
  | write (ptr src : Nat)
  | calc (op : BOp) (dst a b : Nat)
  | le (a b yes no : Nat)
  | halt

end Reach.Model

/-!
Specification of exact online reachability on a uniform word RAM.
Only the instruction and operation alphabets are shared with the library.
-/
namespace ContractAudit
open Reach.Model (Ins BOp)

/-- Arcs on labels below `n`. Input order is arbitrary and loops are permitted. -/
abbrev Edges (n : Nat) := List (Fin n × Fin n)

/-- The three commands set an arc, clear an arc, or ask a directed reachability question. -/
inductive Action | add | remove | ask
  deriving DecidableEq

/-- A command on one ordered pair. The endpoints may coincide. -/
structure Request (n : Nat) where
  how : Action
  x : Fin n
  y : Fin n

variable {n : Nat}

/-- Set or clear the specified ordered pair, even if its bit is already correct.
A query leaves the arc list unchanged. -/
def applyRequest (E : Edges n) (q : Request n) : Edges n :=
  let rest := E.filter fun a => decide (a ≠ (q.x, q.y))
  match q.how with
  | .add => (q.x, q.y) :: rest
  | .remove => rest
  | .ask => E

/-- From the current vertex, visit exactly the listed successive vertices by
directed edges and finish at `dest`. The list may be empty. -/
def follows {V : Type} (edge : V → V → Prop) (dest : V) : V → List V → Prop
  | v, [] => v = dest
  | v, u :: us => edge v u ∧ follows edge dest u us

/-- Existence of a finite directed walk, allowing length zero and repeated vertices. -/
def walk {V : Type} (edge : V → V → Prop) (v dest : V) :=
  ∃ us, follows edge dest v us

/-- Adjacency in the simple undirected support, omitting loops and ignoring direction. -/
def joined (E : Edges n) (x y : Fin n) :=
  x ≠ y ∧ ((x,y) ∈ E ∨ (y,x) ∈ E)

/-- A minor model for the pattern `link` on `k` labels. The branch sets are
nonempty, pairwise disjoint and connected, with every required adjacency. -/
def contains (E : Edges n) (k : Nat) (link : Fin k → Fin k → Prop) : Prop :=
  ∃ X : Fin k → Fin n → Prop,
    (∀ i, ∃ x, X i x) ∧
    (∀ i j, i ≠ j → ∀ x, X i x → ¬X j x) ∧
    (∀ i x y, X i x → X i y →
      walk (fun a b => X i a ∧ X i b ∧ joined E a b) x y) ∧
    ∀ i j, link i j → ∃ x y, X i x ∧ X j y ∧ joined E x y

/-- The support contains neither the five-clique nor the complete bipartite graph with parts of size three as a minor. -/
def planar (E : Edges n) :=
  ¬contains E 5 (fun i j => i ≠ j) ∧
  ¬contains E 6 (fun i j => (i.val < 3 ∧ j.val ≥ 3) ∨ (j.val < 3 ∧ i.val ≥ 3))

/-- Every command preserves planarity. There is no requirement on how successive
embeddings are related. The theorem checks initial planarity separately. -/
def legal : Edges n → List (Request n) → Prop
  | _, [] => True
  | E, q :: qs => planar (applyRequest E q) ∧ legal (applyRequest E q) qs

/-- A memory image indexed by natural numbers. The accessible part is an initial segment. -/
abbrev Memory := Nat → Nat

/-- Cells hold unsigned `w`-bit words and the memory vanishes outside the first `s` cells. -/
def fits (w s : Nat) (m : Memory) :=
  (∀ i, m i < 2^w) ∧ ∀ i, i ≥ s → m i = 0

/-- Write a word at one address, leaving every other cell unchanged. -/
def change (m : Memory) (i v : Nat) : Memory := fun j => if j = i then v else m j

/-- Three zero cells, the vertex and arc counts, then consecutive ordered
pairs in input order. Every remaining cell initially holds zero. -/
def initWords (E : Edges n) : Memory :=
  let r := [0,0,0,n,E.length] ++ E.flatMap fun (x,y) => [x.val,y.val]
  fun j => r[j]?.getD 0

/-- Place the opcode and two labels in cells zero through two for the next call. -/
def supply (m : Memory) (q : Request n) : Memory :=
  let a := match q.how with | .add => 1 | .remove => 2 | .ask => 3
  change (change (change m 0 a) 1 q.x.val) 2 q.y.val

/-- Reduce the result modulo two to the word width. Division by zero returns
zero and remainder by zero returns the dividend, as for natural numbers in Lean. -/
def calculate (w : Nat) (x y : Nat) (op : BOp) :=
  (match op with
   | .plus => x+y
   | .minus => x+2^w-y
   | .times => x*y
   | .div => x/y
   | .mod => x%y
   | .band => x &&& y
   | .bor => x ||| y
   | .bxor => x ^^^ y) % 2^w

/-- Stop on a violated address bound or exhausted instruction budget.
The only successful result is an actual halt with its instruction count.
The budget is the auditor's recursion counter and is never a RAM operand. -/
def run (p : List Ins) (w s : Nat) : Nat → Nat → Memory → Option (Nat × Memory)
  | 0, _, _ => none
  | f+1, pc, m =>
    let resume := fun j a => (run p w s f j a).map (fun z => (z.1+1,z.2))
    match p[pc]? with
    | none => none
    | some .halt => some (1,m)
    | some (.const d v) =>
      if d < s then resume (pc+1) (change m d (v % 2^w)) else none
    | some (.read d a) =>
      if d < s ∧ a < s ∧ m a < s then resume (pc+1) (change m d (m (m a))) else none
    | some (.write a b) =>
      if a < s ∧ b < s ∧ m a < s then resume (pc+1) (change m (m a) (m b)) else none
    | some (.calc op d a b) =>
      if d < s ∧ a < s ∧ b < s then
        resume (pc+1) (change m d (calculate w (m a) (m b) op))
      else none
    | some (.le a b y z) =>
      if a < s ∧ b < s then resume (if m a ≤ m b then y else z) m else none

/-- The auditor saves only unused edit budget. A query has an independent
limit and leaves the saved amount unchanged. All calls include four transfers. -/
def succeeds (p : List Ins) (w s T : Nat) :
    Edges n → Memory → Nat → List (Request n) → Prop
  | _, _, _, [] => True
  | E, m, left, q :: qs =>
    let limit := if q.how = .ask then T else left + T
    match run p w s limit 0 (supply m q) with
    | none => False
    | some (t,h) =>
      t+4 ≤ limit ∧ fits w s h ∧
      (q.how = .ask →
        let yes := walk (fun x y => (x,y) ∈ E) q.x q.y
        (h 0 = 1 ∧ yes) ∨ (h 0 = 0 ∧ ¬yes)) ∧
      succeeds p w s T (applyRequest E q) h
        (if q.how = .ask then left else limit-(t+4)) qs

/-- Two finite programs and the constants `C` and `d` are fixed before the size `n`.
The word width is `C` times the bit length of `n+2`. For that size, the space
bound `s` and the time bound `T` are independent of the graph and the history.
Initialization includes the input words. The space bound covers all addresses
used, including temporary allocations. Only powers of the bit length are hidden
in the near-linear bounds and in the five-eighths time exponent.

For each legal finite history, queries must answer exactly in at most `T` steps
each, and every prefix with `u` edits spends at most `u * T` on edits. This includes
adaptive histories and permits an expensive reset on one edit. -/
def Statement : Prop :=
  ∃ (start next : List Ins) (C d : Nat), 0 < C ∧
    ∀ n, let log := (n+2).log2 + 1
         let w := C*log
         let K := C*log^d
         ∃ s T, 5+n ≤ s ∧ s ≤ 2^w ∧ s ≤ K*(n+2) ∧ T^8 ≤ K^8*(n+2)^5 ∧
           ∀ E : Edges n, E.Nodup → planar E →
             5+2*E.length ≤ s ∧ fits w s (initWords E) ∧
             match run start w s (K*(n+2)) 0 (initWords E) with
             | none => False
             | some (t,m) =>
               t+5+2*E.length ≤ K*(n+2) ∧ fits w s m ∧
               ∀ qs, legal E qs → succeeds next w s T E m 0 qs

/-- Deterministic exact online reachability on planar digraphs, with near-linear
initialization and peak space, amortized edit time and worst-case query time
both bounded by the five-eighths power up to logarithmic factors. -/
theorem checked : Statement := by
  sorry

end ContractAudit
