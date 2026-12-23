module

public import Std

@[expose] public section
set_option autoImplicit false

/-! First-order data and the primitive operations of the machine. -/

namespace MSSC

variable {A B : Type}

/-- A sum over a list with multiplicities. -/
def mass (xs : List A) (f : A → Nat) := (xs.map f).sum

/-- Ordered tuples over an alphabet, with multiplicities. -/
def draws (xs : List A) : Nat → List (List A)
  | 0 => [[]]
  | r+1 => xs.flatMap fun a => (draws xs r).map (a :: ·)

/-- Cartesian product in lexicographic order of positions. -/
def cross (xs : List A) (ys : List B) :=
  xs.flatMap fun a => ys.map fun b => (a,b)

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

def fst : Datum → Datum | .pair x _ => x | _ => .nil
def snd : Datum → Datum | .pair _ y => y | _ => .nil
def natural : Datum → Nat | .num n => n | _ => 0
def integer : Datum → Int | .signed n => n | _ => 0
def head (d : Datum) : Datum → Datum | .cons x _ => x | _ => d
def tail : Datum → Datum | .cons _ l => l | _ => .nil
def empty : Datum → Bool | .nil => true | _ => false

def store : List Datum → Datum
  | [] => .nil
  | a::l => .cons a (store l)
def items : Datum → List Datum
  | .cons a l => a :: items l
  | _ => []

/-- The unused suffix of either list stays untouched. -/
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

def label (d : Datum) : Datum → Datum | .node v _ _ => v | _ => d
def left : Datum → Datum | .node _ l _ => l | _ => .nil
def right : Datum → Datum | .node _ _ r => r | _ => .nil

def find (d : Datum) : List Bool → Datum → Datum
  | [], t => label d t
  | false::s, t => find d s t.left
  | true::s, t => find d s t.right

def put (d v : Datum) : List Bool → Datum → Datum
  | [], t => .node v t.left t.right
  | false::s, t => .node (label d t) (put d v s t.left) t.right
  | true::s, t => .node (label d t) t.left (put d v s t.right)

def lookup (table key : Datum) := find table.fst (key.path []) table.snd

/-- Right-to-left insertion preserves the order in each bucket. -/
def insert (add : Bool) (p t : Datum) : Datum :=
  let k := p.fst.path []
  let d := if add then signed 0 else nil
  let old := find d k t
  let v := if add then signed (p.snd.integer + old.integer) else cons p.snd old
  put d v k t

def build (add : Bool) (xs : List Datum) :=
  pair (if add then signed 0 else nil) (xs.foldr (insert add) nil)

/-- Maximum magnitude in a batch of signed records, in bits. -/
def maxBits (xs : List Datum) :=
  xs.foldr (fun p b => max (bits p.snd.integer.natAbs) b) 0

end Datum

/-- Binary arithmetic, with Euclidean division and remainder. -/
inductive Arithmetic where
  | add | sub | mul | div | mod | le | min | max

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

inductive Instruction where
  | copy | fst | snd | lit (i : Int) | bitSize | cast | toNat
  | compute (a : Arithmetic) | move (up : Bool) | eq | nil | cons | empty | tail | head
  | length | range | zip | flatten | get | group | scatter

namespace Instruction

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

inductive Meter where
  | work | space

/-- Space counts cumulative allocation, including a constant allowance for
control and for assembling small tuples at each instruction. The program
itself holds all literal constants. -/
def Meter.link : Meter → Nat | .work => 1 | .space => 12
def Meter.counter (m : Meter) (j : Nat) := match m with
  | .work => bits j
  | .space => 12 * bits j
def Meter.bill (m : Meter) (i : Instruction) (x : Datum) (t : Nat) : Prop :=
  match m with
  | .work => i.charge x + 1 ≤ t
  | .space => 12 ≤ t ∧ ((∃ v, i = .lit v) ∨ Allocate x (i.act x) (t-12))

/-- Finite deterministic execution with an integer upper bound on work. -/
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

abbrev Time := Run .work
abbrev Space := Run .space

/-!
## Computing with reusable workspaces

A producer emits finite lists of records to a common dictionary. Each
ordinary program finishes within a single workspace. The arguments
passed to a repeated body share the same environment. The producer
releases that body's scratch space before processing the next item.
The consumer copies keys and payloads or adds to signed counters.
-/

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

inductive Schedule where
  | localRun (p : Program)
  | gather (add : Bool) (p : Producer)
  | pair (p q : Schedule)
  | seq (p q : Schedule)
  | test (p q : Schedule)
  | each (p : Schedule)
  | serial (p : Schedule)
  | loop (p : Schedule)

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

end MSSC
