module

public import Std

@[expose] public section
set_option autoImplicit false

/-!
# Faster min-sum subset convolution by sharing rows

Both input arrays have length 2^n. Entries are arbitrary signed integers
of absolute value less than 2^b. The output contains the least sum
over complementary parts of each subset. For every
input the program is deterministic and exact. Its worst-case work is
bounded by a polynomial in the dimension and the bit bound times
(280873497 / 100000000)^n. One finite program works for all dimensions
and bit bounds, including zero. It gets no preprocessing advice.

A program manipulates pointers to immutable values. All data are finite trees.
Dictionaries use binary tries with signed and self-delimiting keys. The
rules below specify the instruction set, a reference evaluator and the
inductive meanings of work and cumulative allocation bounds. Time
adds the costs of all calls. Fuel in the evaluator bounds depth.
Space includes control, new records, and bits of new numbers. The
additional I/O allowance covers sequential reading and writing.
No function is a machine value.

## Reading the claims

The second theorem bounds peak space by 2^n times a polynomial in n
and the bit bound, at a worst-case time base of 2.870244. The additional
rules model three calls in succession and reuse their storage.
The third theorem returns all values and the smallest minimizing indices
with the same exponential base as the first. The fourth theorem improves
the time base at the smaller peak space to 2.851786. A sequence of
passes computes provisional outputs and takes pointwise minima.

Each pass can stream a list of records into a trie. Work covers every
record while peak storage covers the temporary workspace and the retained
keys and values.

The fifth theorem gives both values and least witnesses at time
base 2.80873497 with peak storage base 2.57998897. It charges every split
and the full copies of all returned tables.
The sixth theorem also computes least witnesses at time base 2.851786
with peak storage base 2. A fixed program converts the inputs, a fixed
schedule performs each pass and another fixed program converts back.

The seventh theorem gives both values and least witnesses with work
base 2.80873497 and peak base 2.57998897. It makes the precision dependence
explicit in both bounds with just a factor (b+1)^2.
The eighth theorem reduces this to (b+1) times a factor whose cube
lies between b+1 and 32(b+1). Its constants are uniform in both n and b.

The ninth theorem gives a family of schedules indexed by a fixed
positive number of levels. The precision bound includes a root
factor in the small regime and no such factor for long inputs.
The tenth theorem absorbs this root using a strict power estimate
and obtains a factor of b+1 times a polynomial in n+bits(b+1)+2
at time base 2.808735 and peak storage base 2.579989.

The eleventh theorem gives a linear factor b+1 times a polynomial
in n alone at those bases. Both bases become 2 when b is at least
2^(n*n+3*n). One schedule handles every precision.
The twelfth theorem uses one program with work and cumulative
allocation bounded by (n+2)^e * (2^n*(b+1) + 2^(c*n)) for some
absolute c and e. The program receives neither exponent.

The thirteenth theorem permits any split parameter m between 0 and n.
It charges a linear precision factor and includes an endpoint at work
base 2.858890 and peak base 2. The split is an extra size parameter.
All claims include work for accessing the two explicit inputs
and producing the entire output.

The problem definition is Convolution. Inputs and outputs are lists
of signed integers in increasing mask order, starting at index zero.
The first, third and fifth claims need only the lists. Other versions
use a dimension and bit bound as size parameters. Every valid bit
bound is allowed, and the two lists always contain all input values.
The output must be attained at each mask and no larger than the sum
at any submask. All arithmetic is exact.
-/

namespace MSSC

variable {A : Type}

/-- Sum the weights f over all list entries with multiplicity. -/
def mass (xs : List A) (f : A → Nat) := (xs.map f).sum

/-- Absolute bit length with space for zero and a sign. -/
def bits (n : Nat) := n.log2 + 2

/-- Immutable objects, with shared tails and subtrees. A dictionary
is a pair of a default value and a binary trie. -/
inductive Datum where
  | flag : Bool → Datum
  | num : Nat → Datum
  | signed : Int → Datum
  | pair : Datum → Datum → Datum
  | nil : Datum
  | cons : Datum → Datum → Datum
  | node : Datum → Datum → Datum → Datum

namespace Datum

/-- First component of a pair, or the empty list otherwise. -/
def fst : Datum → Datum | .pair x _ => x | _ => .nil
/-- Second component of a pair, or the empty list otherwise. -/
def snd : Datum → Datum | .pair _ y => y | _ => .nil
/-- Value of a natural-number record, with default zero. -/
def natural : Datum → Nat | .num n => n | _ => 0
/-- Value of a signed record, with default zero. -/
def integer : Datum → Int | .signed n => n | _ => 0
/-- First item of a list cell, with supplied default d. -/
def head (d : Datum) : Datum → Datum | .cons x _ => x | _ => d
/-- Suffix following the first cell, with default empty list. -/
def tail : Datum → Datum | .cons _ l => l | _ => .nil
/-- Test for the empty list constructor. -/
def empty : Datum → Bool | .nil => true | _ => false

/-- Represent a list by cells in order, ending at the empty list. -/
def store : List Datum → Datum
  | [] => .nil
  | a::l => .cons a (store l)
/-- Read consecutive list cells, stopping at any other constructor. -/
def items : Datum → List Datum
  | .cons a l => a :: items l
  | _ => []

/-- Pair corresponding entries up to the length of the shorter list. -/
def zip : Datum → Datum → Datum
  | .cons x xs, .cons y ys => .cons (.pair x y) (zip xs ys)
  | _, _ => .nil

/-- Size used for the linear charge for keys. -/
def width : Datum → Nat
  | .flag _ => 1
  | .num n => bits n
  | .signed i => bits i.natAbs
  | .pair a b => a.width + b.width + 1
  | .nil => 1
  | .cons a b => a.width + 1 + b.width
  | .node v l r => v.width + l.width + r.width + 1

/-- A self-delimiting string of low bits followed by the remaining fields. -/
def digits (n : Nat) (rest : List Bool) : List Bool :=
  if n = 0 then false :: rest
  else true :: decide (n%2=1) :: digits (n/2) rest
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

/-- Three tag bits per constructor, with explicit signs and delimiters. -/
def path : Datum → List Bool → List Bool
  | .flag b, u => false::false::false::b::u
  | .num n, u => false::false::true::digits n u
  | .signed i, u => false::true::false::decide (i < 0)::digits i.natAbs u
  | .pair a b, u => false::true::true::a.path (b.path u)
  | .nil, u => true::false::false::u
  | .cons a b, u => true::false::true::a.path (b.path u)
  | .node v l r, u => true::true::false::v.path (l.path (r.path u))

/-- Value at a trie node, with supplied default d. -/
def label (d : Datum) : Datum → Datum | .node v _ _ => v | _ => d
/-- Zero child of a trie node, with default empty tree. -/
def left : Datum → Datum | .node _ l _ => l | _ => .nil
/-- One child of a trie node, with default empty tree. -/
def right : Datum → Datum | .node _ _ r => r | _ => .nil

/-- Follow a bit string in a trie, returning d if the path is absent. -/
def find (d : Datum) : List Bool → Datum → Datum
  | [], t => label d t
  | false::s, t => find d s t.left
  | true::s, t => find d s t.right

/-- Copy the path, using d at missing nodes, and set its final label to v. -/
def put (d v : Datum) : List Bool → Datum → Datum
  | [], t => .node v t.left t.right
  | false::s, t => .node (label d t) (put d v s t.left) t.right
  | true::s, t => .node (label d t) t.left (put d v s t.right)

/-- Follow the key's code in the trie with the dictionary's default. -/
def lookup (table key : Datum) := find table.fst (key.path []) table.snd

/-- Right-to-left insertion preserves the order in each bucket. -/
def insert (add : Bool) (p t : Datum) : Datum :=
  let k := p.fst.path []
  let d := if add then signed 0 else nil
  let old := find d k t
  let v := if add then signed (p.snd.integer + old.integer) else cons p.snd old
  put d v k t

/-- Group the records by key. With add set, sum their signed values instead. -/
def build (add : Bool) (xs : List Datum) :=
  pair (if add then signed 0 else nil) (xs.foldr (insert add) nil)

/-- Maximum magnitude in a batch of signed records, in bits. -/
def maxBits (xs : List Datum) :=
  xs.foldr (fun p b => max (bits p.snd.integer.natAbs) b) 0

end Datum

/-- Binary arithmetic, with Euclidean division and remainder. -/
inductive Arithmetic where
  | add | sub | mul | div | mod | le | min | max

/-- Signed arithmetic. Division and remainder use Lean's Euclidean convention.
The order test returns one for true and zero for false. -/
def Arithmetic.apply : Arithmetic → Int → Int → Int
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)
  | .div => (· / ·)
  | .mod => (· % ·)
  | .le => fun a b => if a ≤ b then 1 else 0
  | .min => Min.min
  | .max => Max.max

/-- Schoolbook multiplication and division use the product of the
operand widths. A comparison or additive update needs only a scan. -/
def Arithmetic.cost (op : Arithmetic) (u v : Nat) : Nat :=
  match op with
  | .mul | .div | .mod => u*v
  | _ => u+v

/-- Integral binary shifts, charged even for discarded bits. -/
def dyadic (up : Bool) (x : Int) (d : Nat) : Int :=
  if up then x * (2:Int)^d else x / (2:Int)^d

/-- Primitive operations on records. Lookup, grouping and accumulation
use the tries defined above. Only program literals are fixed in advance. -/
inductive Instruction where
  | copy | fst | snd | lit (i : Int) | bitSize | cast | toNat
  | compute (a : Arithmetic) | move (up : Bool) | eq | nil | cons | empty | tail | head
  | length | range | zip | flatten | get | group | scatter

namespace Instruction

/-- Result of one instruction on the input record x. -/
def act (op : Instruction) (x : Datum) : Datum :=
  match op with
  | .copy => x
  | .fst => x.fst
  | .snd => x.snd
  | .lit i => .signed i
  | .bitSize => .num (bits x.natural)
  | .cast => .signed x.natural
  | .toNat => .num x.integer.toNat
  | .compute a => .signed (a.apply x.fst.integer x.snd.integer)
  | .move up => .signed (dyadic up x.fst.integer x.snd.natural)
  | .eq => .flag (decide (x.fst.path [] = x.snd.path []))
  | .nil => .nil
  | .cons => .cons x.fst x.snd
  | .empty => .flag x.empty
  | .tail => x.tail
  | .head => Datum.head x.snd x.fst
  | .length => .num x.items.length
  | .range => .store ((List.range x.natural).map Datum.num)
  | .zip => x.fst.zip x.snd
  | .flatten => .store (x.items.flatMap Datum.items)
  | .get => x.fst.lookup x.snd
  | .group => .build false x.items
  | .scatter => .build true x.items

/-- Work in addition to dispatch. Reading a record field gives a handle.
A signed scatter budgets for the largest partial sum on every update. -/
def charge (op : Instruction) (x : Datum) : Nat :=
  match op with
  | .bitSize | .cast => bits x.natural
  | .toNat => bits x.integer.natAbs
  | .compute a => a.cost (bits x.fst.integer.natAbs) (bits x.snd.integer.natAbs)
  | .move _ => bits x.fst.integer.natAbs + x.snd.natural + 2
  | .eq => x.fst.width + x.snd.width
  | .length => x.items.length + 1
  | .range => (x.natural + 1) * bits x.natural
  | .zip => x.fst.items.length + 1
  | .flatten => mass x.items (fun v => v.items.length + 1)
  | .get => x.snd.width
  | .group => mass x.items (fun p => p.fst.width + 1)
  | .scatter =>
    let l := x.items
    let b := Datum.maxBits l + bits l.length
    mass l (fun p => p.fst.width + b)
  | _ => 1

end Instruction

/-- A program is a finite tree. A recursive node first generates the
list of child inputs, then processes those inputs, then combines the answers.
The forest instruction processes the same recursion on a list. -/
inductive Program where
  | atom (i : Instruction)
  | pair (p q : Program)
  | seq (p q : Program)
  | test (p q : Program)
  | each (p : Program)
  | loop (p : Program)
  | tree (p q : Program)
  | forest (p q : Program)

/-- A reference evaluator. Fuel bounds recursion depth. The separate
work judgment below sums over all branches actually taken. -/
def execute : Nat → Program → Datum → Option Datum
  | 0, _, _ => none
  | _+1, .atom i, x => some (i.act x)
  | f+1, .pair p q, x => do
    return .pair (← execute f p x) (← execute f q x)
  | f+1, .seq p q, x => do
    execute f q (← execute f p x)
  | f+1, .test p _, .pair x (.flag true) => execute f p x
  | f+1, .test _ q, .pair x (.flag false) => execute f q x
  | _+1, .each _, .pair _ .nil => some .nil
  | f+1, .each p, .pair x (.cons y l) => do
    return .cons (← execute f p (.pair x y)) (← execute f (.each p) (.pair x l))
  | _+1, .loop _, .pair _ (.pair (.num 0) s) => some s
  | f+1, .loop p, .pair x (.pair (.num (j+1)) s) => do
    let v ← execute f (.loop p) (.pair x (.pair (.num j) s))
    execute f p (.pair x (.pair (.num j) v))
  | f+1, .tree p q, x => do
    let l ← execute f p x
    let ys ← execute f (.forest p q) l
    execute f q (.pair x ys)
  | _+1, .forest _ _, .nil => some .nil
  | f+1, .forest p q, .cons x l => do
    return .cons (← execute f (.tree p q) x) (← execute f (.forest p q) l)
  | _+1, _, _ => none

/-- A previously allocated record reachable from x. The empty list and
the signed zero are permanent constants. -/
inductive Reach (x : Datum) : Datum → Prop
  | self : Reach x x
  | nil : Reach x .nil
  | zero : Reach x (.signed 0)
  | fst {v} : Reach x v → Reach x v.fst
  | snd {v} : Reach x v → Reach x v.snd
  | head {v d} : Reach x v → Reach x d → Reach x (Datum.head d v)
  | tail {v} : Reach x v → Reach x v.tail
  | label {v d} : Reach x v → Reach x d → Reach x (Datum.label d v)
  | left {v} : Reach x v → Reach x v.left
  | right {v} : Reach x v → Reach x v.right

/-- An allocation budget for producing a result from an existing root.
Count one unit per new record plus the bits of fresh integers (the bits
include their sign and a digit for zero). A shared record can be reused.
The chain rule adds the two budgets even if records become unreachable. -/
inductive Allocate : Datum → Datum → Nat → Prop
  | reuse {x : Datum} {v} : Reach x v → Allocate x v 0
  | flag {x : Datum} (b) : Allocate x (.flag b) 1
  | num {x : Datum} (n) : Allocate x (.num n) (bits n + 1)
  | signed {x : Datum} (v) : Allocate x (.signed v) (bits v.natAbs + 1)
  | pair {x : Datum} {v w a b} : Allocate x v a → Allocate x w b → Allocate x (.pair v w) (a+b+1)
  | cons {x : Datum} {v w a b} : Allocate x v a → Allocate x w b → Allocate x (.cons v w) (a+b+1)
  | node {x : Datum} {u v w a b c} : Allocate x u a → Allocate x v b → Allocate x w c →
      Allocate x (.node u v w) (a+b+c+1)
  | chain {x : Datum} {v w a b} : Allocate x v a → Allocate v w b → Allocate x w (a+b)
  | pad {x : Datum} {v a b} : Allocate x v a → a ≤ b → Allocate x v b

/-- Select the work or cumulative allocation charge for a run. -/
inductive Meter where
  | work | space

/-- Space counts cumulative allocation, including a constant allowance for
control and for assembling small tuples at each instruction. The program
itself holds all literal constants. -/
def Meter.link : Meter → Nat | .work => 1 | .space => 12
/-- Control and counter charge for the iteration with index j. -/
def Meter.counter (m : Meter) (j : Nat) := match m with
  | .work => bits j
  | .space => 12 * bits j
/-- An instruction fits in t units. Literals already belong to the program. -/
def Meter.bill (m : Meter) (i : Instruction) (x : Datum) (t : Nat) : Prop :=
  match m with
  | .work => i.charge x + 1 ≤ t
  | .space => 12 ≤ t ∧ ((∃ v, i = .lit v) ∨ Allocate x (i.act x) (t-12))

/-- Finite deterministic execution with an upper bound for the selected meter. -/
inductive Run (m : Meter) : Program → Datum → Datum → Nat → Prop
  | atom {x : Datum} {t : Nat} (i : Instruction) :
      m.bill i x t → Run m (.atom i) x (i.act x) t
  | pair {p q : Program} {x y z : Datum} {a b t : Nat} :
      Run m p x y a → Run m q x z b → a+b+m.link ≤ t → Run m (.pair p q) x (.pair y z) t
  | seq {p q : Program} {x y z : Datum} {a b t : Nat} :
      Run m p x y a → Run m q y z b → a+b+m.link ≤ t → Run m (.seq p q) x z t
  | yes {p q : Program} {x y : Datum} {a t : Nat} :
      Run m p x y a → a+m.link ≤ t → Run m (.test p q) (.pair x (.flag true)) y t
  | no {p q : Program} {x y : Datum} {a t : Nat} :
      Run m q x y a → a+m.link ≤ t → Run m (.test p q) (.pair x (.flag false)) y t
  | empty {p : Program} {x : Datum} {t : Nat} :
      m.link ≤ t → Run m (.each p) (.pair x .nil) .nil t
  | each {p : Program} {x y z l r : Datum} {a b t : Nat} :
      Run m p (.pair x y) z a → Run m (.each p) (.pair x l) r b →
      a+b+m.link ≤ t → Run m (.each p) (.pair x (.cons y l)) (.cons z r) t
  | zero {p : Program} {x s : Datum} {t : Nat} :
      m.link ≤ t → Run m (.loop p) (.pair x (.pair (.num 0) s)) s t
  | loop {p : Program} {x u v w : Datum} {j a b t : Nat} :
      Run m (.loop p) (.pair x (.pair (.num j) u)) v a →
      Run m p (.pair x (.pair (.num j) v)) w b →
      a+b+m.counter j ≤ t → Run m (.loop p) (.pair x (.pair (.num (j+1)) u)) w t
  | tree {p q : Program} {x l r y : Datum} {a b c t : Nat} :
      Run m p x l a → Run m (.forest p q) l r b → Run m q (.pair x r) y c →
      a+b+c+m.link ≤ t → Run m (.tree p q) x y t
  | nil {p q : Program} {t : Nat} :
      m.link ≤ t → Run m (.forest p q) .nil .nil t
  | forest {p q : Program} {x y l r : Datum} {a b t : Nat} :
      Run m (.tree p q) x y a → Run m (.forest p q) l r b →
      a+b+m.link ≤ t → Run m (.forest p q) (.cons x l) (.cons y r) t

/-- Work summed over all executed instructions and control steps. -/
abbrev Time := Run .work
/-- Cumulative allocation in the same execution, including control. -/
abbrev Space := Run .space

/-!
## Computing with reusable workspaces

A producer emits finite lists of records to a common dictionary. Each
ordinary program finishes within a single workspace. The arguments
passed to a repeated body share the same environment. The producer
releases that body's scratch space before processing the next item.
The consumer copies keys and payloads or adds to signed counters.
-/

/-- Send a batch, prepare the input of a producer, or repeat a producer
over a list with a shared environment. -/
inductive Producer where
  | send (p : Program)
  | prep (p : Program) (q : Producer)
  | many (q : Producer)

/-- A right fold streams entries into the trie. The tail of the list
is processed first so the order in each bucket is preserved. -/
def push (add : Bool) : Nat → Producer → Datum → Datum → Option Datum
  | 0, _, _, _ => none
  | f+1, .send p, x, t => do
    let l ← execute f p x
    return l.items.foldr (Datum.insert add) t
  | f+1, .prep p q, x, t => do
    let y ← execute f p x
    push add f q y t
  | _+1, .many _, .pair _ .nil, t => some t
  | f+1, .many q, .pair x (.cons a l), t => do
    let u ← push add f (.many q) (.pair x l) t
    push add f q (.pair x a) u
  | _+1, .many _, _, _ => none

/-- The list in this relation specifies the stream, without requiring
its materialization. The two costs are work before dictionary insertion
and peak temporary storage in units of 32 allocation slots. -/
inductive Traffic : Producer → Datum → List Datum → Nat → Nat → Prop
  | send {p x d a t s} :
      Time p x d a → Space p x d (32*a) →
      a+d.items.length+1 ≤ t → a+d.items.length+1 ≤ s →
      Traffic (.send p) x d.items t s
  | prep {p q x y l a b c t s} :
      Time p x y a → Space p x y (32*a) → Traffic q y l b c →
      a+b+1 ≤ t → a+c+1 ≤ s → Traffic (.prep p q) x l t s
  | nil {q x t s} : 1 ≤ t → 1 ≤ s → Traffic (.many q) (.pair x .nil) [] t s
  | cons {q x y ys l r a b c d t s} :
      Traffic q (.pair x y) l a b → Traffic (.many q) (.pair x ys) r c d →
      a+c+1 ≤ t → max b d+1 ≤ s →
      Traffic (.many q) (.pair x (.cons y ys)) (l++r) t s

/-- In a grouped table every emitted record is retained. For signed
accumulation one counter per distinct key suffices. A covering list
can overestimate the number of keys. No such list is read at runtime. -/
def Slots (add : Bool) (l : List Datum) (r : Nat) : Prop :=
  if add then ∃ keys : List Datum, keys.length ≤ r ∧ ∀ z ∈ l, z.fst ∈ keys
  else l.length ≤ r

/-- Programs with streaming and workspace reuse. Serial traversal saves
the results and releases each temporary workspace between calls. -/
inductive Schedule where
  | localRun (p : Program)
  | gather (add : Bool) (p : Producer)
  | pair (p q : Schedule)
  | seq (p q : Schedule)
  | test (p q : Schedule)
  | each (p : Schedule)
  | serial (p : Schedule)
  | loop (p : Schedule)

/-- Fuel-limited evaluation of a schedule. Serial and ordinary list
traversals have the same output and different storage rules. -/
def dispatch : Nat → Schedule → Datum → Option Datum
  | 0, _, _ => none
  | f+1, .localRun p, x => execute (f+1) p x
  | f+1, .gather add p, x => do
    let t ← push add f p x .nil
    return .pair (if add then .signed 0 else .nil) t
  | f+1, .pair p q, x => do
    return .pair (← dispatch f p x) (← dispatch f q x)
  | f+1, .seq p q, x => do
    dispatch f q (← dispatch f p x)
  | f+1, .test p _, .pair x (.flag true) => dispatch f p x
  | f+1, .test _ q, .pair x (.flag false) => dispatch f q x
  | _+1, .each _, .pair _ .nil => some .nil
  | f+1, .each p, .pair x (.cons y l) => do
    return .cons (← dispatch f p (.pair x y)) (← dispatch f (.each p) (.pair x l))
  | _+1, .serial _, .pair _ .nil => some .nil
  | f+1, .serial p, .pair x (.cons y l) => do
    return .cons (← dispatch f p (.pair x y)) (← dispatch f (.serial p) (.pair x l))
  | _+1, .loop _, .pair _ (.pair (.num 0) s) => some s
  | f+1, .loop p, .pair x (.pair (.num (j+1)) s) => do
    let v ← dispatch f (.loop p) (.pair x (.pair (.num j) s))
    dispatch f p (.pair x (.pair (.num j) v))
  | _+1, _, _ => none

/-- An allowance of a at parameter v pays for at most (v+1)*a
work and 32*a peak allocation. Gather reuses space and charges
all producer work plus a quadratic bit cost for each update. The
width w covers the key, value, and carry bits for every partial sum.
The serial instruction keeps deep copies of the results. It adds
the work of every call but can reuse the temporary workspace. -/
inductive Allowance : Nat → Schedule → Datum → Datum → Nat → Prop
  | localRun {v p x y a} :
      Time p x y a → Space p x y (32*a) → Allowance v (.localRun p) x y a
  | gather {v add p x l t s w r a} :
      Traffic p x l t s → Slots add l r →
      (∀ z ∈ l, z.width + bits l.length + 1 ≤ w) →
      (∀ q : List Datum, q.Sublist l →
        Allocate x (Datum.build add q) (16*((r+1)*(w+1)^2))) →
      t + (l.length+1)*(w+1)^2 + 1 ≤ (v+1)*a →
      s + (r+1)*(w+1)^2 + 1 ≤ a →
      Allowance v (.gather add p) x (Datum.build add l) a
  | pair {v p q x y z a b t} :
      Allowance v p x y a → Allowance v q x z b → a+b+1 ≤ t → Allowance v (.pair p q) x (.pair y z) t
  | seq {v p q x y z a b t} :
      Allowance v p x y a → Allowance v q y z b → a+b+1 ≤ t → Allowance v (.seq p q) x z t
  | yes {v p q x y a t} :
      Allowance v p x y a → a+1 ≤ t → Allowance v (.test p q) (.pair x (.flag true)) y t
  | no {v p q x y a t} :
      Allowance v q x y a → a+1 ≤ t → Allowance v (.test p q) (.pair x (.flag false)) y t
  | empty {v p x t} :
      1 ≤ t → Allowance v (.each p) (.pair x .nil) .nil t
  | each {v p x y z l r a b t} :
      Allowance v p (.pair x y) z a → Allowance v (.each p) (.pair x l) r b →
      a+b+1 ≤ t → Allowance v (.each p) (.pair x (.cons y l)) (.cons z r) t
  | serial {v u p x} {l r : List Datum} {a w t} :
      r.length = l.length →
      (∀ y z, (y,z) ∈ l.zip r → Allowance u p (.pair x y) z a) →
      (∀ z ∈ r, z.width ≤ w) →
      l.length*((u+1)*a + w + 1)+1 ≤ (v+1)*t →
      a+l.length*(w+1)+1 ≤ t →
      Allowance v (.serial p) (.pair x (.store l)) (.store r) t
  | zero {v p x s t} :
      1 ≤ t → Allowance v (.loop p) (.pair x (.pair (.num 0) s)) s t
  | loop {v p x u y w j a b t} :
      Allowance v (.loop p) (.pair x (.pair (.num j) u)) y a →
      Allowance v p (.pair x (.pair (.num j) y)) w b →
      a+b+bits j ≤ t → Allowance v (.loop p) (.pair x (.pair (.num (j+1)) u)) w t
  | pad {v p x y a t} : Allowance v p x y a → a ≤ t → Allowance v p x y t

/-- Floor of the main exponential work factor, with base below 2.9. -/
def rate (n : Nat) := 280873497 ^ n / 100000000 ^ n

/-- Floor of the simultaneous exponential peak storage factor. -/
def peakRate (n : Nat) := 257998897 ^ n / 100000000 ^ n

/-- Analysis parameter, independent of the instructions. -/
def pace (n : Nat) := rate n / peakRate n

/-- A flat array in order of increasing subset index. -/
def array (a : List Int) := Datum.store (a.map Datum.signed)

/-- Header with dimension and bit bound, followed by the two arrays. -/
def arrays (n b : Nat) (f g : List Int) :=
  Datum.pair (.num n) (.pair (.num b) (.pair (array f) (array g)))

/-- Entry S must be attained by some submask T and must be at most the
value of every candidate. Bitwise AND tests inclusion, and S - T
removes the bits of T. The lengths ensure all these indices are valid. -/
def Convolution (n : Nat) (f g h : List Int) : Prop :=
  h.length = 2^n ∧ ∀ S < 2^n,
    let value := fun T => f.getD T 0 + g.getD (S - T) 0
    (∃ T ≤ S, T &&& S = T ∧ h.getD S 0 = value T) ∧
    ∀ T ≤ S, T &&& S = T → h.getD S 0 ≤ value T

/-! A second algorithm splits off leading coordinates and reuses space
between three recursive calls. The fixed schedule p runs at the leaves.
A leaf is charged its full work and peak allowance. Each internal
node keeps the three flat results, releases each child's scratch space
before the next call, and returns the zero half followed by the pointwise
minimum for the one half in increasing index order. -/

/-- The number of coordinates left to the main program. -/
def kept (n : Nat) := 149*n / 222

/-- Floor of the exponential work factor for the fixed leading split. -/
def streamRate (n : Nat) := 2870244^n / 1000000^n

/-- Project a flat machine array to its integer entries. The leaf
rules require precisely the matching signed array before projection. -/
def decodeList (x : Datum) : List Int := x.items.map Datum.integer

/-- Split the most significant bit. The outer recursion has exact
depth d. Fuel bounds the depth of the program at each leaf. -/
def stream (p : Schedule) (fuel m b : Nat) : Nat → List Int → List Int → Option (List Int)
  | 0, f, g => (dispatch fuel p (arrays m b f g)).map decodeList
  | d+1, f, g => do
    let r := 2^(m+d)
    let u ← stream p fuel m b d (f.take r) (g.take r)
    let v ← stream p fuel m b d (f.drop r) (g.take r)
    let w ← stream p fuel m b d (f.take r) (g.drop r)
    return u ++ v.zipWith min w

/-- Dimensions and magnitudes of a flat array at a block boundary. -/
def BlockFits (n b : Nat) (l : List Int) : Prop :=
  l.length = 2^n ∧ ∀ v ∈ l, Int.natAbs v < 2^b

/-- Work and space allowance at a node, exclusive of the calls.
It covers control, splitting, flat copies, output decoding, comparisons
and the storage of all the returned flat arrays. An output uses at most
one extra magnitude bit. -/
def scanCost (n b : Nat) := 128 * 2^n * (n+2)^2 * (b+1)

/-- A looser polynomial allowance used between complete passes. -/
def overhead (n b : Nat) := 128 * 2^n * (n+b+2)^3

/-- The final two arguments bound work and peak space. A parent pays
the sum of child times and the maximum of child workspaces. -/
inductive Stages (p : Schedule) (m b : Nat) :
    Nat → List Int → List Int → List Int → Nat → Nat → Prop
  | leaf {f g h : List Int} {v a : Nat} :
      BlockFits m b f → BlockFits m b g → BlockFits m (b+1) h →
      Allowance v p (arrays m b f g) (array h) a →
      Stages p m b 0 f g h (scanCost m b + (v+1)*a) (scanCost m b + 32*a)
  | split {d t₀ t₁ t₂ s₀ s₁ s₂ : Nat} {f₀ f₁ g₀ g₁ u v w : List Int} :
      Stages p m b d f₀ g₀ u t₀ s₀ →
      Stages p m b d f₁ g₀ v t₁ s₁ →
      Stages p m b d f₀ g₁ w t₂ s₂ →
      Stages p m b (d+1) (f₀++f₁) (g₀++g₁) (u ++ v.zipWith min w)
        (scanCost (m+d+1) b + (t₀+t₁+t₂))
        (scanCost (m+d+1) b + max s₀ (max s₁ s₂))

/-- Number of independent passes for the alternative small-space algorithm. -/
def passes (n : Nat) := 2706927^n / 2000000^n + 1

/-- The work multiplier of an independent pass is gear n plus one. -/
def gear (n : Nat) := 1053514^n / 1000000^n

/-- Floor of the exponential work factor over all passes combined. -/
def passRate (n : Nat) := 2851786^n / 1000000^n

/-- The per-pass program receives an index followed by the ordinary input. -/
def passInput (n b j : Nat) (f g : List Int) := Datum.pair (.num j) (arrays n b f g)

/-- Evaluate consecutive passes. The recursion on the count is a tail call.
Only the two inputs, counters, current answer and one workspace are live. -/
def repeatPass (p : Schedule) (fuel n b : Nat) (f g : List Int) :
    Nat → List Int → Option (List Int)
  | 0, h => some h
  | j+1, h => do
    let a ← dispatch fuel p (passInput n b j f g)
    repeatPass p fuel n b f g j (h.zipWith min (decodeList a))

/-- A loop runs from the highest index to zero. At each step the old
workspace is released, and the accumulator and result fit b+1 magnitude
bits. The local allowance covers input, copying, output, flags, counters
and componentwise comparisons. -/
inductive Passes (p : Schedule) (n b : Nat) (f g : List Int) :
    Nat → List Int → List Int → Nat → Nat → Prop
  | done {h : List Int} :
      BlockFits n (b+1) h →
      Passes p n b f g 0 h h (overhead n b) (overhead n b)
  | step {j t u v : Nat} {h a y : List Int} :
      j < passes n →
      BlockFits n b f → BlockFits n b g → BlockFits n (b+1) h → BlockFits n (b+1) a →
      Allowance (gear n) p (passInput n b j f g) (array a) t →
      Passes p n b f g j (h.zipWith min a) y u v →
      Passes p n b f g (j+1) h y (overhead n b + (gear n+1)*t + u) (max (overhead n b + 32*t) v)

/-- Initial upper bound. Two b-bit signed inputs sum to at most this. -/
def ceilingArray (n b : Nat) := List.replicate (2^n) (Int.ofNat (2^(b+1)-1))

/-- Along with every minimum, return the smallest numeric index of
a submask attaining it. The two flat output lists use signed integers. -/
def LeastWitness (n : Nat) (f g h w : List Int) : Prop :=
  w.length = 2^n ∧ ∀ S < 2^n,
    let value := fun T => f.getD T 0 + g.getD (S-T) 0
    ∃ T ≤ S, T &&& S = T ∧ w.getD S 0 = (T : Int) ∧ h.getD S 0 = value T ∧
      ∀ U ≤ S, U &&& S = U → h.getD S 0 = value U → T ≤ U

/-- Linear scans before and after the independent passes. In the middle
the magnitude bound is enlarged from b to n+b bits. -/
def pipeline (p : Program) (r : Schedule) (q : Program) (fuel n b : Nat) (f g : List Int) :
    Option Datum := do
  let data ← execute fuel p (arrays n b f g)
  let h ← repeatPass r fuel n (n+b) (decodeList data.snd.snd.fst) (decodeList data.snd.snd.snd)
    (passes n) (ceilingArray n (n+b))
  execute fuel q (.pair (.num n) (array h))

/-- Both conversion programs pay their full cumulative allocations.
The overhead covers the external arrays, decoding and control. -/
def Pipeline (p : Program) (r : Schedule) (q : Program) (n b : Nat) (f g : List Int)
    (out : Datum) (t s : Nat) :=
  ∃ (a c z : List Int) (i j u v : Nat),
    BlockFits n (n+b) a ∧ BlockFits n (n+b) c ∧ BlockFits n (n+b+1) z ∧
    Time p (arrays n b f g) (arrays n (n+b) a c) i ∧
    Space p (arrays n b f g) (arrays n (n+b) a c) (32*i) ∧
    Passes r n (n+b) a c (passes n) (ceilingArray n (n+b)) z u v ∧
    Time q (.pair (.num n) (array z)) out j ∧ Space q (.pair (.num n) (array z)) out (32*j) ∧
    overhead n (n+b)+i+u+j ≤ t ∧ overhead n (n+b)+32*i+v+32*j ≤ s

/-- Linear scans before and after the split recursion. In the middle
the magnitude bound is enlarged from b to n+b bits. -/
def tuned (p : Program) (r : Schedule) (q : Program) (fuel m n b : Nat) (f g : List Int) :
    Option Datum := do
  let data ← execute fuel p (arrays n b f g)
  let h ← stream r fuel m (n+b) (n-m)
    (decodeList data.snd.snd.fst) (decodeList data.snd.snd.snd)
  execute fuel q (.pair (.num n) (array h))

/-- Both conversion programs pay their full cumulative allocations.
The overhead covers the external arrays, decoding and control. -/
def Tuned (p : Program) (r : Schedule) (q : Program) (m n b : Nat) (f g : List Int)
    (out : Datum) (t s : Nat) :=
  ∃ (a c z : List Int) (i j u v : Nat),
    BlockFits n (n+b) a ∧ BlockFits n (n+b) c ∧ BlockFits n (n+b+1) z ∧
    Time p (arrays n b f g) (arrays n (n+b) a c) i ∧
    Space p (arrays n b f g) (arrays n (n+b) a c) (32*i) ∧
    Stages r m (n+b) (n-m) a c z u v ∧
    Time q (.pair (.num n) (array z)) out j ∧ Space q (.pair (.num n) (array z)) out (32*j) ∧
    scanCost n (n+b)+i+u+j ≤ t ∧ scanCost n (n+b)+32*i+v+32*j ≤ s

/-- A uniform deterministic algorithm for exact signed min-sum subset convolution.
One program and one polynomial exponent work for every input. The program
receives the two flat arrays alone. The parameters n and b in this theorem
measure size and are absent from the machine input. -/
theorem min_sum_subset_convolution :
    ∃ (p : Program) (e : Nat),
    ∀ (n b : Nat) (f g : List Int), f.length = 2^n → g.length = 2^n →
      (∀ v ∈ f, Int.natAbs v < 2^b) → (∀ v ∈ g, Int.natAbs v < 2^b) →
    ∃ (h : List Int) (t : Nat),
      Convolution n f g h ∧ Time p (.pair (array f) (array g)) (array h) t ∧
      Space p (.pair (array f) (array g)) (array h) (32*t) ∧
      t + 2^n * (n+b+2)^3 ≤ (n+b+2)^e * (rate n + 1) ∧
      (∀ fuel ≥ t, execute fuel p (.pair (array f) (array g)) = some (array h)) ∧
      ∀ y t', Time p (.pair (array f) (array g)) y t' → y = array h := by
  sorry

/-- The sequential version keeps the same signed array specification,
spends a polynomial times 2.870244^n work, and uses only a polynomial
times 2^n peak space. -/
theorem low_space_convolution :
    ∃ (p : Schedule) (e : Nat),
    ∀ (n b : Nat) (f g : List Int), f.length = 2^n → g.length = 2^n →
      (∀ v ∈ f, Int.natAbs v < 2^b) → (∀ v ∈ g, Int.natAbs v < 2^b) →
    ∃ (h : List Int) (t s : Nat),
      Convolution n f g h ∧
      Stages p (kept n) b (n-kept n) f g h t s ∧
      t ≤ (n+b+2)^e*(streamRate n + 1) ∧ s ≤ (n+b+2)^e*2^n ∧
      (∀ fuel ≥ t, stream p fuel (kept n) b (n-kept n) f g = some h) ∧
      ∀ y t' s', Stages p (kept n) b (n-kept n) f g y t' s' → y = h := by
  sorry

/-- Returning the smallest minimizing index in every tie costs
the same exponential base as the values alone. The two arrays are the
entire input. -/
theorem convolution_with_witnesses :
    ∃ (p : Program) (e : Nat),
    ∀ (n b : Nat) (f g : List Int), f.length = 2^n → g.length = 2^n →
      (∀ v ∈ f, Int.natAbs v < 2^b) → (∀ v ∈ g, Int.natAbs v < 2^b) →
    ∃ (h w : List Int) (t : Nat),
      Convolution n f g h ∧ LeastWitness n f g h w ∧
      Time p (.pair (array f) (array g)) (.pair (array h) (array w)) t ∧
      Space p (.pair (array f) (array g)) (.pair (array h) (array w)) (32*t) ∧
      t + 2*2^n*(n+b+2)^3 ≤ (n+b+2)^e * (rate n + 1) ∧
      (∀ fuel ≥ t, execute fuel p (.pair (array f) (array g)) =
        some (.pair (array h) (array w))) ∧
      ∀ y t', Time p (.pair (array f) (array g)) y t' → y = .pair (array h) (array w) := by
  sorry

/-- A stronger small-space bound by running independent passes on
different collections of cuts. The per-pass program is fixed and
receives only the pass index in addition to the ordinary input. -/
theorem batched_convolution :
    ∃ (p : Schedule) (e : Nat),
    ∀ (n b : Nat) (f g : List Int), f.length = 2^n → g.length = 2^n →
      (∀ v ∈ f, Int.natAbs v < 2^b) → (∀ v ∈ g, Int.natAbs v < 2^b) →
    ∃ (h : List Int) (t s : Nat),
      Convolution n f g h ∧
      Passes p n b f g (passes n) (ceilingArray n b) h t s ∧
      t ≤ (n+b+2)^e*(passRate n + 1) ∧ s ≤ (n+b+2)^e*2^n ∧
      (∀ fuel ≥ t, repeatPass p fuel n b f g (passes n) (ceilingArray n b) = some h) ∧
      ∀ y t' s', Passes p n b f g (passes n) (ceilingArray n b) y t' s' → y = h := by
  sorry

/-- With streaming and serial reuse, the fastest time base also permits
a peak allocation base of 2.57998897, including the least witnesses.
Only the arrays are given. The allowance a pays for (pace n + 1) * a work
and 32 * a peak storage, including the scan for both size parameters. -/
theorem streamed_convolution :
    ∃ (p : Schedule) (e : Nat),
    ∀ (n b : Nat) (f g : List Int), f.length = 2^n → g.length = 2^n →
      (∀ v ∈ f, Int.natAbs v < 2^b) → (∀ v ∈ g, Int.natAbs v < 2^b) →
    ∃ (h w : List Int) (a : Nat),
      Convolution n f g h ∧ LeastWitness n f g h w ∧
      Allowance (pace n) p (.pair (array f) (array g)) (.pair (array h) (array w)) a ∧
      (pace n+1)*a + 2*2^n*(n+b+2)^3 ≤ (n+b+2)^e*(rate n+1) ∧
      32*a + 2*2^n*(n+b+2)^3 ≤ (n+b+2)^e*(peakRate n+1) ∧
      (∀ fuel ≥ (pace n+1)*a, dispatch fuel p (.pair (array f) (array g)) =
        some (.pair (array h) (array w))) ∧
      ∀ y a', Allowance (pace n) p (.pair (array f) (array g)) y a' →
        y = .pair (array h) (array w) := by
  sorry

/-- Least witnesses in the smaller space bound, with both conversion
programs included in the cost. -/
theorem batched_with_witnesses :
    ∃ (p : Program) (r : Schedule) (q : Program) (e : Nat),
    ∀ (n b : Nat) (f g : List Int), f.length = 2^n → g.length = 2^n →
      (∀ v ∈ f, Int.natAbs v < 2^b) → (∀ v ∈ g, Int.natAbs v < 2^b) →
    ∃ (h w : List Int) (t s : Nat),
      Convolution n f g h ∧ LeastWitness n f g h w ∧
      Pipeline p r q
        n b f g (.pair (array h) (array w)) t s ∧
      t ≤ (n+b+2)^e*(passRate n+1) ∧ s ≤ (n+b+2)^e*2^n ∧
      (∀ fuel ≥ t, pipeline p r q
        fuel n b f g = some (.pair (array h) (array w))) ∧
      ∀ y t' s', Pipeline p r q
        n b f g y t' s' → y = .pair (array h) (array w) := by
  sorry

/-- Quadratic dependence on the precision. Both polynomial overheads
now depend only on the dimension. The schedule returns both arrays. -/
theorem quadratic_bit_convolution :
    ∃ (p : Schedule) (e : Nat),
    ∀ (n b : Nat) (f g : List Int), f.length = 2^n → g.length = 2^n →
      (∀ v ∈ f, Int.natAbs v < 2^b) → (∀ v ∈ g, Int.natAbs v < 2^b) →
    ∃ (h w : List Int) (a : Nat),
      Convolution n f g h ∧ LeastWitness n f g h w ∧
      Allowance (pace n) p (arrays n b f g) (.pair (array h) (array w)) a ∧
      (pace n+1)*a + 2*2^n*(n+b+2)^2 ≤ (n+2)^e*((b+1)^2*(rate n+1)) ∧
      32*a + 2*2^n*(n+b+2)^2 ≤ (n+2)^e*((b+1)^2*(peakRate n+1)) ∧
      (∀ fuel ≥ (pace n+1)*a, dispatch fuel p (arrays n b f g) =
        some (.pair (array h) (array w))) ∧
      ∀ y a', Allowance (pace n) p (arrays n b f g) y a' →
        y = .pair (array h) (array w) := by
  sorry

/-- Blockwise refinement with explicit subquadratic dependence on the
input bit bound. One schedule with work base 2.80873497 and peak base 2.57998897
returns all values and least witnesses. -/
theorem blockwise_convolution :
    ∃ (p : Schedule) (e : Nat) (r : Nat → Nat),
    (∀ b, b+1 ≤ r b ^ 3 ∧ r b ^ 3 ≤ (b+1)*32) ∧
    ∀ (n b : Nat) (f g : List Int), f.length = 2^n → g.length = 2^n →
      (∀ v ∈ f, Int.natAbs v < 2^b) → (∀ v ∈ g, Int.natAbs v < 2^b) →
    ∃ (h w : List Int) (a : Nat),
      Convolution n f g h ∧ LeastWitness n f g h w ∧
      Allowance (pace n) p (arrays n b f g) (.pair (array h) (array w)) a ∧
      (pace n+1)*a + 2*2^n*(n+b+2) ≤ (n+2)^e*((b+1)*r b*(rate n+1)) ∧
      32*a + 2*2^n*(n+b+2) ≤ (n+2)^e*((b+1)*r b*(peakRate n+1)) ∧
      (∀ fuel ≥ (pace n+1)*a, dispatch fuel p (arrays n b f g) =
        some (.pair (array h) (array w))) ∧
      ∀ y a', Allowance (pace n) p (arrays n b f g) y a' →
        y = .pair (array h) (array w) := by
  sorry

/-- For every fixed number j+1 of levels, reduce the precision overhead
to a (j+1)-st root factor or less. Beyond the stated threshold, the
overhead is just polynomial in n and the logarithm of the precision.
The precision after packing the least witness is n+b+1. -/
theorem digit_convolution :
    ∀ j : Nat,
    ∃ (p : Schedule) (e : Nat) (r : Nat → Nat → Nat),
    (∀ n b, 0 < r n b ∧ r n b ^ (j+1) ≤ (b+1)*(4*2^(j+1)) ∧
      (2^(n/3) ≤ b → r n b = 1)) ∧
    ∀ (n b : Nat) (f g : List Int), f.length = 2^n → g.length = 2^n →
      (∀ v ∈ f, Int.natAbs v < 2^b) → (∀ v ∈ g, Int.natAbs v < 2^b) →
    ∃ (h w : List Int) (a : Nat),
      Convolution n f g h ∧ LeastWitness n f g h w ∧
      Allowance (pace n) p (arrays n b f g) (.pair (array h) (array w)) a ∧
      (pace n+1)*a + 2*2^n*(n+b+2) ≤
        (n+bits (n+b+1)+2)^e*((n+b+1)*r n (n+b)*(rate n+1)) ∧
      32*a + 2*2^n*(n+b+2) ≤
        (n+bits (n+b+1)+2)^e*((n+b+1)*r n (n+b)*(peakRate n+1)) ∧
      (∀ fuel ≥ (pace n+1)*a, dispatch fuel p (arrays n b f g) =
        some (.pair (array h) (array w))) ∧
      ∀ y a', Allowance (pace n) p (arrays n b f g) y a' →
        y = .pair (array h) (array w) := by
  sorry

/-- Quasilinear precision dependence at fixed exponential bases.
The one schedule and the polynomial exponent work for all dimensions
and all signed integer widths, including b=0. -/
theorem quasilinear_convolution :
    ∃ (p : Schedule) (e : Nat),
    ∀ (n b : Nat) (f g : List Int), f.length = 2^n → g.length = 2^n →
      (∀ v ∈ f, Int.natAbs v < 2^b) → (∀ v ∈ g, Int.natAbs v < 2^b) →
    ∃ (h w : List Int) (a : Nat),
      Convolution n f g h ∧ LeastWitness n f g h w ∧
      Allowance (pace n) p (arrays n b f g) (.pair (array h) (array w)) a ∧
      (pace n+1)*a + 2*2^n*(n+b+2) ≤
        (n+bits (b+1)+2)^e*((b+1)*(280873500^n/100000000^n+1)) ∧
      32*a + 2*2^n*(n+b+2) ≤
        (n+bits (b+1)+2)^e*((b+1)*(257998900^n/100000000^n+1)) ∧
      (∀ fuel ≥ (pace n+1)*a, dispatch fuel p (arrays n b f g) =
        some (.pair (array h) (array w))) ∧
      ∀ y a', Allowance (pace n) p (arrays n b f g) y a' →
        y = .pair (array h) (array w) := by
  sorry

/-- Linear precision dependence in the record model, with a
polynomial in n alone. The same schedule attains input-length
work and storage up to that polynomial for very wide integers. -/
theorem linear_precision_convolution :
    ∃ (p : Schedule) (e : Nat),
    ∀ (n b : Nat) (f g : List Int), f.length = 2^n → g.length = 2^n →
      (∀ v ∈ f, Int.natAbs v < 2^b) → (∀ v ∈ g, Int.natAbs v < 2^b) →
    let v := if 2^(n*n+3*n) ≤ b then 0 else pace n
    let R := if 2^(n*n+3*n) ≤ b then 2^n else 280873500^n/100000000^n + 1
    let H := if 2^(n*n+3*n) ≤ b then 2^n else 257998900^n/100000000^n + 1
    ∃ (h w : List Int) (a : Nat),
      Convolution n f g h ∧ LeastWitness n f g h w ∧
      Allowance v p (arrays n b f g) (.pair (array h) (array w)) a ∧
      (v+1)*a + 2*2^n*(n+b+2) ≤
        (n+2)^e*((b+1)*R) ∧
      32*a + 2*2^n*(n+b+2) ≤
        (n+2)^e*((b+1)*H) ∧
      (∀ fuel ≥ (v+1)*a, dispatch fuel p (arrays n b f g) =
        some (.pair (array h) (array w))) ∧
      ∀ y a', Allowance v p (arrays n b f g) y a' →
        y = .pair (array h) (array w) := by
  sorry

/-- The additive term in this bound depends only on n. The
program works for all precisions and receives no cost exponent. -/
theorem additive_convolution :
    ∃ (p : Program) (c e : Nat),
    ∀ (n b : Nat) (f g : List Int), f.length = 2^n → g.length = 2^n →
      (∀ v ∈ f, Int.natAbs v < 2^b) → (∀ v ∈ g, Int.natAbs v < 2^b) →
    ∃ (h w : List Int) (a : Nat),
      Convolution n f g h ∧ LeastWitness n f g h w ∧
      Time p (arrays n b f g) (.pair (array h) (array w)) a ∧
      Space p (arrays n b f g) (.pair (array h) (array w)) (32*a) ∧
      32*a + 2*2^n*(n+b+2) ≤ (n+2)^e*(2^n*(b+1)+2^(c*n)) ∧
      (∀ fuel ≥ a, execute fuel p (arrays n b f g) =
        some (.pair (array h) (array w))) ∧
      ∀ y t, Time p (arrays n b f g) y t → y = .pair (array h) (array w) := by
  sorry

/-- One schedule supports every split depth and charges a linear
factor in precision. A particular choice gives time base 2.858890
and space base 2 with least witnesses. -/
theorem tradeoff_convolution :
    ∃ (p q : Program) (r : Schedule) (e : Nat),
    ∀ (m n b : Nat) (f g : List Int), m ≤ n → f.length = 2^n → g.length = 2^n →
      (∀ v ∈ f, Int.natAbs v < 2^b) → (∀ v ∈ g, Int.natAbs v < 2^b) →
    ∃ (h w : List Int) (t s : Nat),
      Convolution n f g h ∧ LeastWitness n f g h w ∧
      Tuned p r q m n b f g (.pair (array h) (array w)) t s ∧
      t ≤ (n+2)^e*((b+1)*(3^(n-m)*(280873500^m/100000000^m+1))) ∧
      s ≤ (n+2)^e*((b+1)*(2^n+(257998900^m/100000000^m+1))) ∧
      (m = 2243*n/3067 →
        t ≤ (n+2)^e*((b+1)*(285889000^n/100000000^n+1)) ∧
        s ≤ (n+2)^e*((b+1)*2^n)) ∧
      (∀ fuel ≥ t, tuned p r q fuel m n b f g = some (.pair (array h) (array w))) ∧
      ∀ y t' s', Tuned p r q m n b f g y t' s' → y = .pair (array h) (array w) := by
  sorry

end MSSC
