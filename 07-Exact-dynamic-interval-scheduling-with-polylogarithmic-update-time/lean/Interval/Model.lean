module

public import Std

@[expose] public section

/-! Online interval scheduling on a comparison machine. Jobs carry distinct
handles. The input may contain repeated endpoint pairs. The proofs use these declarations throughout the library. -/
set_option linter.unusedVariables false


namespace Interval

structure Job (α : Type := Nat) [LT α] where
  key : Nat
  l : α
  r : α
  pos : l < r
deriving DecidableEq, Repr

abbrev Pool (α : Type := Nat) [LT α] := List (Job α)

inductive Edit (α : Type := Nat) [LT α] where
  | put (i : Job α)
  | del (key : Nat)
deriving DecidableEq, Repr

structure Params where
  n : Nat
  w : Nat
  pos : 0 < n
  fits : n ≤ 2^w

structure Result (S : Type) where
  state : S
  answer : Nat
  work : Nat
  peak : Nat

variable {α : Type} [LT α] [LE α]

def Compatible (i j : Job α) : Prop := i.r ≤ j.l ∨ j.r ≤ i.l

def Independent (s x : Pool α) : Prop := x ⊆ s ∧ x.Pairwise Compatible

def MaximumPacking (s : Pool α) (k : Nat) : Prop :=
  (∃ x, Independent s x ∧ x.length = k) ∧
  ∀ x, Independent s x → x.length ≤ k

structure Domain where
  T : Type
  lt : T → T → Prop
  test : DecidableRel lt
  irrefl : ∀ a, ¬lt a a
  chain : ∀ {a b c}, lt a b → lt b c → lt a c
  antisymm : ∀ {a b}, ¬lt a b → ¬lt b a → a = b
variable {τ : Domain}

namespace Domain

instance (s : Domain) : LT s.T := ⟨s.lt⟩

instance (s : Domain) : LE s.T := ⟨fun a b => ¬s.lt b a⟩

instance (s : Domain) : DecidableLT s.T := s.test

instance (s : Domain) : DecidableEq s.T := fun a b =>
  if h : a < b then .isFalse (fun e => s.irrefl a (e ▸ h))
  else if g : b < a then .isFalse (fun e => s.irrefl b (e ▸ g))
  else .isTrue (s.antisymm h g)

end Domain

namespace OrderedKeys

structure Token (τ : Domain) where
  time : τ.T
  role : Nat
  slot : Nat
deriving DecidableEq

def finish (j : Job τ.T) : Token τ := ⟨j.r,0,j.key⟩

def Token.before (x y : Token τ) : Prop :=
  x.time < y.time ∨ (x.time = y.time ∧ (x.role < y.role ∨
    (x.role = y.role ∧ x.slot < y.slot)))

instance : LT (Token τ) := ⟨Token.before⟩

instance : LE (Token τ) := ⟨fun x y => ¬Token.before y x⟩

instance (x y : Token τ) : Decidable (x < y) := by
  change Decidable (Token.before x y)
  unfold Token.before
  infer_instance

instance (x y : Token τ) : Decidable (x ≤ y) := by
  change Decidable (¬y < x)
  infer_instance

inductive Tree (τ : Domain) where
  | empty
  | node (n : Nat) (pivot : Token τ) (l r : Tree τ)

namespace Tree

def size : (Tree τ) → Nat
  | .empty => 0
  | .node n .. => n

def fork (x : Token τ) (l r : Tree τ) := node (l.size+1+r.size) x l r

end Tree

inductive Slots (τ : Domain) where
  | nil
  | item (v : Option (Job τ.T))
  | fork (l r : Slots τ)

namespace Slots

def left : (Slots τ) → (Slots τ)
  | .fork l _ => l
  | _ => .nil

def right : (Slots τ) → (Slots τ)
  | .fork _ r => r
  | _ => .nil

def value : (Slots τ) → Option (Job τ.T)
  | .item j => j
  | _ => none

end OrderedKeys.Slots

open OrderedKeys (Token Tree Slots finish)

namespace Direct

inductive Point (τ : Domain) where
  | bot
  | atKey (u : τ.T) (side : Nat)
deriving DecidableEq, Inhabited

namespace Point

def center (u : τ.T) : Point τ := .atKey u 1

def prev : Point τ → Point τ
  | .bot => .bot
  | .atKey t s => .atKey t (s-1)

def next : Point τ → Point τ
  | .bot => .bot
  | .atKey t s => .atKey t (s+1)

def lt : Point τ → Point τ → Bool
  | _, .bot => false
  | .bot, .atKey .. => true
  | .atKey x s, .atKey y t => decide (x < y ∨ x = y ∧ s < t)

end Point

structure Value (τ : Domain) where
  count : Nat
  last : Point τ
deriving Inhabited

abbrev Tag (τ : Domain) := Option (Value τ)

def Value.add (o : Value τ) (k : Nat) : Value τ := ⟨k + o.count, o.last⟩

namespace Rope

def pick : Tag τ → Tag τ → Tag τ
  | some e, _ => some e
  | none, t => t

def past (k : Nat) (z : Point τ) (v : Value τ) : Bool :=
  decide (v.count < k ∨ (v.count = k ∧ ¬v.last.lt z = true))

end Rope

def fuel (w : Params) := 16*(w.n+1)

def leftOf (x : Token τ) (i : Job τ.T) : Bool := decide (finish i < x)

abbrev Fence (τ : Domain) := Option (Token τ)

def bound : Fence τ → Point τ
  | none => .bot
  | some x => .center x.time

abbrev Path := List Bool

namespace Tick

def crossPoint (v : Value τ) (y : Point τ) := if v.last.lt y then y else y.next

end Direct.Tick

namespace Live

open Direct

/- A locator is a path-copied tree. For a prefix it indexes starts.
For a single batch it indexes finishes. A limit is one position
past the maximum, or bottom for the empty set. -/

def later (x y : Point τ) : Point τ := if x.lt y then y else x

inductive Action (τ : Domain) where
  | clear
  | paint (v : Value τ)
  | keep
deriving Inhabited

inductive Choice (τ : Domain) where
  | use (action : Action τ)
  | cut (k : Point τ)

abbrev Commands (τ : Domain) := List (Point τ × Action τ)

structure Batch (τ : Domain) where
  actions : Commands τ
  leaves : Nat
  time : Nat

inductive Plan (τ : Domain) where
  | page (cmd : Action τ)
  | node (cut : Point τ) (l r : Plan τ)

structure Median (τ : Domain) where
  plan : Plan τ
  rest : Commands τ
  ticks : Nat

def firstKey (xs : Commands τ) := (xs.head?.map Prod.fst).getD .bot

def sameTag : Tag τ → Tag τ → Bool
  | none,none => true
  | some u,some v => decide (u.count = v.count ∧ u.last = v.last)
  | _,_ => false

def say : Tag τ → Action τ
  | none => .clear
  | some v => .paint v

def stackCap (w : Params) := 14000000000000*w.n

def capacity (w : Params) := 1+stackCap w

def K : Nat := 1000000000000000000

namespace RAM

/- The immutable part of a store is an arena of fixed-format cells.
The list is a mathematical array, indexed from zero. Its length is
the bump cursor. A word reference is either a small literal or a
single physical address. No pointer is an extensional data structure. -/

inductive Ptr (τ : Domain) where
  | nil
  | addr (i : Nat)
  | flat (v : Tag τ)
  | hit (limit finish : Point τ)
  | localJob (i : Job τ.T)
deriving Inhabited

structure Links (τ : Domain) where
  a : Ptr τ := .nil
  b : Ptr τ := .nil
  c : Ptr τ := .nil
  d : Ptr τ := .nil
  e : Ptr τ := .nil
  f : Ptr τ := .nil

inductive Header (τ : Domain) where
  | rope (ht : Nat) (edge sample : Tag τ) (cut : Point τ)
  | index
  | locator (limit fence : Point τ)
  | owner (count : Nat)
  | frame (rank : Nat)

structure Cell (τ : Domain) where
  head : Header τ
  refs : Links τ

abbrev Heap (τ : Domain) := List (Cell τ)

def load (h : Heap τ) : Ptr τ → Links τ
  | .addr i => match h[i]? with
    | some cell => cell.refs
    | none => {}
  | _ => {}

end RAM

namespace Eval

/- A comparison-RAM evaluation tree. One visit is one bounded local
case (including constant arithmetic, tests, record reads, and writes).
Sequence reuses local space. A hold is a region of the scratch stack
reserved for the duration of its body. It need not be initialized.
The call site pays for the cursor changes. No trace is stored at run
time. We interpret it by the two folds below. -/

inductive Trace where
  | done
  | visit
  | seq (first second : Trace)
  | hold (blocks : Nat) (body : Trace)
deriving Inhabited

def nodes : Slots τ → Nat
  | .nil => 0
  | .item _ => 1
  | .fork l r => 1 + nodes l + nodes r

def planCells : Plan τ → Nat
  | .page _ => 1
  | .node _ l r => planCells l+planCells r+1

/-- Only an output and the counter used by the allocation trigger
need travel up the actual recursion. -/

structure Packet (α : Type) where
  out : α
  heap : Nat

/-- Count the spatial records themselves, independently of the size
cached in each one. Empty children are inline. -/

def vertices : Tree τ → Nat
  | .empty => 0
  | .node _ _ l r => vertices l + 1 + vertices r

/-- The comparison interface takes capacity alone. -/

def byCapacity (n : Nat) (p : 0 < n) : Params :=
  ⟨n,n.log2+1,p,Nat.le_of_lt Nat.lt_log2_self⟩

end Eval

namespace Width

/- Numeric bounds depend only on capacity. The lifetime of the
sequence and the order type of the endpoints play no role. -/

def span (n : Nat) := K*n^4

end Width

open RAM Eval

namespace Phys

/-- Result of an actual arena transformer. The trace is a cost
interpretation. It does not appear in any addressable field. -/

structure Op (τ : Domain) (α : Type) where
  mem : Heap τ
  value : α
  code : Trace

def Op.same {α : Type} (h : Heap τ) (v : α) : Op τ α := ⟨h,v,.done⟩

def push (h : Heap τ) (head : Header τ) (p : Links τ) : Op τ (Ptr τ) :=
  ⟨h ++ [⟨head,p⟩],.addr h.length,.done⟩

/-- A bounded, single-cell view. In particular its children are
addresses or literals, never recursively unfolded values. -/

inductive Branch (τ : Domain) where
  | run (v : Tag τ)
  | node (ht : Nat) (edge sample : Tag τ) (k : Point τ) (l r : Ptr τ)

def peek (h : Heap τ) : Ptr τ → Branch τ
  | .flat v => .run v
  | .addr i =>
    match h[i]? with
    | some ⟨.rope ht e s k,q⟩ => .node ht e s k q.a q.b
    | _ => .run none
  | _ => .run none

def ht (h : Heap τ) (p : Ptr τ) : Nat :=
  match peek h p with
  | .run _ => 0
  | .node n .. => n

def edge (h : Heap τ) (p : Ptr τ) : Tag τ :=
  match peek h p with
  | .run v | .node _ v .. => v

def sample (h : Heap τ) (p : Ptr τ) : Tag τ :=
  match peek h p with
  | .run v | .node _ _ v .. => v

def fork (h : Heap τ) (x : Point τ) (p q : Ptr τ) :=
  push h (.rope (max (ht h p) (ht h q)+1) (edge h q)
    (Rope.pick (sample h p) (sample h q)) x) {a:=p,b:=q}

def twist (h : Heap τ) (x y z : Point τ) (a b c d : Ptr τ) :=
  let left := fork h x a b
  let right := fork left.mem z c d
  fork right.mem y left.value right.value

def rotateL (h : Heap τ) (k : Point τ) (p q : Ptr τ) :=
  match peek h p with
  | .run _ => fork h k p q
  | .node _ _ _ x a b =>
    if ht h b ≤ ht h a then
      let s := fork h k b q
      fork s.mem x a s.value
    else
      match peek h b with
      | .node _ _ _ y c d => twist h x y k a c d q
      | _ => fork h k p q

def rotateR (h : Heap τ) (k : Point τ) (p q : Ptr τ) :=
  match peek h q with
  | .run _ => fork h k p q
  | .node _ _ _ x a b =>
    if ht h a ≤ ht h b then
      let s := fork h k p a
      fork s.mem x s.value b
    else
      match peek h a with
      | .node _ _ _ y c d => twist h k y x p c d b
      | _ => fork h k p q

def balance (h : Heap τ) (k : Point τ) (p q : Ptr τ) :=
  if ht h q+1 < ht h p then rotateL h k p q
  else if ht h p+1 < ht h q then rotateR h k p q
  else fork h k p q

structure Two (τ : Domain) where
  mask : Ptr τ
  full : Ptr τ

structure Sources (τ : Domain) where
  old : Two τ
  base : Ptr τ

def taking (p : Sources τ) : Action τ → Two τ
  | .keep => p.old
  | .clear => ⟨.flat none,p.base⟩
  | .paint v => ⟨.flat (some v),.flat (some v)⟩

inductive BranchD (τ : Domain) where
  | blank
  | job (limit finish : Point τ)
  | node (limit fence : Point τ) (l r : Ptr τ)

def peekD (h : Heap τ) : Ptr τ → BranchD τ
  | .hit x y => .job x y
  | .addr i =>
    match h[i]? with
    | some ⟨.locator x y,s⟩ => .node x y s.a s.b
    | _ => .blank
  | _ => .blank

def limit (h : Heap τ) (p : Ptr τ) : Point τ :=
  match peekD h p with
  | .blank => .bot
  | .job x _ | .node x .. => x

structure Window (τ : Domain) where
  table : Two τ
  starts : Ptr τ
  ends : Ptr τ

def blankPair (τ : Domain) : Two τ := ⟨.flat none,.flat none⟩

def initial (base : Ptr τ) : Sources τ := ⟨blankPair τ,base⟩

structure Base (τ : Domain) where
  tree : Ptr τ
  starts : Ptr τ

structure Region (τ : Domain) where
  main : Base τ
  mask : Ptr τ
  ends : Ptr τ
  bag : Ptr τ

def topPage (h : Heap τ) : Ptr τ → Ptr τ
  | .addr i => (load h (.addr i)).c
  | _ => .flat none

def Base.empty (τ : Domain) : Base τ := ⟨.nil,.nil⟩

def Base.page (p : Base τ) (h : Heap τ) := topPage h p.tree

def Region.view (q : Region τ) (h : Heap τ) : Window τ :=
  ⟨⟨topPage h q.mask,q.main.page h⟩,q.main.starts,q.ends⟩

def Region.borrow (p : Base τ) : Region τ := ⟨p,.nil,.nil,.nil⟩

def Region.single (i : Job τ.T) : Region τ :=
  ⟨⟨.nil,.hit (Point.center i.l).next (.center i.r)⟩,.nil,
    .hit (Point.center i.r).next (.center i.r),.localJob i⟩

def Base.left (p : Base τ) (h : Heap τ) : Base τ :=
  ⟨(load h p.tree).a,(load h p.starts).a⟩

def Region.left (q : Region τ) (h : Heap τ) : Region τ :=
  ⟨q.main.left h,(load h q.mask).a,(load h q.ends).a,(load h q.bag).a⟩

def Base.right (p : Base τ) (h : Heap τ) : Base τ :=
  ⟨(load h p.tree).b,(load h p.starts).b⟩

def Region.right (q : Region τ) (h : Heap τ) : Region τ :=
  ⟨q.main.right h,(load h q.mask).b,(load h q.ends).b,(load h q.bag).b⟩

inductive Cargo (τ : Domain) where
  | empty
  | one (i : Job τ.T)
  | node (count : Nat) (l r : Ptr τ)

def cargo (h : Heap τ) : Ptr τ → Cargo τ
  | .localJob i => .one i
  | .addr i => match h[i]? with
    | some ⟨.owner k,p⟩ => .node k p.a p.b
    | _ => .empty
  | _ => .empty

def count (h : Heap τ) (p : Ptr τ) : Nat :=
  match cargo h p with
  | .empty => 0
  | .one _ => 1
  | .node k .. => k

def pair (h : Heap τ) (p q : Ptr τ) :=
  push h (.owner (count h p+count h q)) {a:=p,b:=q}

def index (h : Heap τ) (l r t : Ptr τ) := push h .index {a:=l,b:=r,c:=t}

def directory (h : Heap τ) (x : Token τ) (l r : Ptr τ) :=
  push h (.locator (later (limit h l) (limit h r)) (.center x.time)) {a:=l,b:=r}

def parent (h : Heap τ) (x : Token τ) (m : Two τ) (u v : Region τ) : Op τ (Region τ) :=
  let a := index h u.main.tree v.main.tree m.full
  let b := directory a.mem x u.main.starts v.main.starts
  let c := index b.mem u.mask v.mask m.mask
  let d := directory c.mem x u.ends v.ends
  let e := pair d.mem u.bag v.bag
  .same e.mem ⟨⟨a.value,b.value⟩,c.value,d.value,e.value⟩

structure LayerRef (τ : Domain) where
  rank : Nat
  patch : Region τ
  next : Ptr τ

def peekF (h : Heap τ) : Ptr τ → Option (LayerRef τ)
  | .addr i => match h[i]? with
    | some ⟨.frame k,s⟩ => some ⟨k,⟨⟨s.a,s.b⟩,s.c,s.d,s.e⟩,s.f⟩
    | _ => none
  | _ => none

def current (h : Heap τ) (p : Ptr τ) : Base τ :=
  match peekF h p with
  | none => .empty _
  | some b => b.patch.main

def save (h : Heap τ) (r : Nat) (q : Region τ) (p : Ptr τ) :=
  push h (.frame r) {a:=q.main.tree,b:=q.main.starts,c:=q.mask,d:=q.ends,e:=q.bag,f:=p}

/-- The only non-host pointer stored by the scheduler is stack. -/

structure Control (τ : Domain) where
  tree : Tree τ
  stack : Ptr τ
  slots : Slots τ

def host (c : Control τ) := vertices c.tree + nodes c.slots

/-- Entire online state. No frame, search page, transition function,
endpoint universe, future edit or proof is supplied to the worker. -/

structure State (τ : Domain) where
  mem : Heap τ
  ctl : Control τ
  age : Nat
  seed : Nat
  delta : Nat
  cached : Nat

def outstanding (s : State τ) := s.mem.length + host s.ctl

/-- Fold of the actual resource readings. All counters in this
observer are specification variables, including the prefix total. -/

structure Usage where
  work : Nat
  peak : Nat
  disposal : Nat

end Phys

namespace Engine

open Phys

/- The controller uses only a finite collection of record layouts.
Lengths of vectors are cached. Arrays, immutable subtrees, paths and
plans travel by reference. A Buffer in a return frame owns its list
cells. The elements other than a job or a token are fixed-size also. -/

structure Stamped (τ : Domain) (α : Type) where
  mem : Heap τ
  value : α
  bill : Nat

structure Built (τ : Domain) (α : Type) where
  mem : Heap τ
  value : α

structure Done (τ : Domain) where
  state : Phys.State τ
  dropped : Nat
  middle : Phys.Control τ
  retireHost : Bool

/-- Parameters for the two variants of the repair predicate.
Only addresses and one threshold are saved. -/

structure Test (τ : Domain) where
  u : Window τ
  v : Window τ
  prior : Option (Ptr τ × Point τ)

/-- Result codes for the return stack. -/

inductive Port where
  | first | border | rope | panel | source
  | tag | key | maybe | flag | value | choice
  | batch | median | table | jobs | halves | region | revision | stack
  | item | slots | tokens | split | tree | path | moved | routed | setup
  | operation | depth | finished | number

abbrev Payload (τ : Domain) : Port → Type
  | .first => Tag τ × Nat
  | .border => Option (Point τ) × Nat
  | .rope => Stamped τ (Ptr τ)
  | .panel => Stamped τ (Two τ)
  | .source => Stamped τ (Sources τ)
  | .tag => Tag τ
  | .key => Point τ
  | .maybe => Option (Point τ)
  | .flag => Bool
  | .value => Value τ
  | .choice => Choice τ
  | .batch => Batch τ
  | .median => Median τ
  | .table => Built τ (Packet (Two τ))
  | .jobs => Pool τ.T
  | .halves => Pool τ.T × Pool τ.T
  | .region => Built τ (Packet (Phys.Region τ))
  | .revision => Built τ (Packet (Phys.Region τ × Point τ))
  | .stack => Built τ (Packet (Ptr τ))
  | .item => Option (Job τ.T)
  | .slots => Slots τ
  | .tokens => List (Token τ)
  | .split => List (Token τ) × List (Token τ)
  | .tree => Tree τ
  | .path => Path
  | .moved => Tree τ × Path
  | .routed => Tree τ × Path × Slots τ
  | .setup => Tree τ × Slots τ
  | .operation => Built τ (Packet (Phys.Control τ))
  | .depth | .number => Nat
  | .finished => Done τ

/-- Observed live vector records of the result. Persistent arrays and
host nodes are in separate regions with their own accounting. -/

def resultCells : (k : Port) → Payload τ k → Nat
  | .jobs,v => v.length
  | .halves,v => v.1.length + v.2.length
  | .tokens,v => v.length
  | .split,v => v.1.length + v.2.length
  | .path,v => v.length
  | .moved,v => v.2.length
  | .routed,v => v.2.1.length
  | .batch,v => v.actions.length
  | .median,v => planCells v.plan + v.rest.length
  | _,_ => 0

abbrev Rgn := Phys.Region

abbrev Ctl := Phys.Control

abbrev J (τ : Domain) := Job τ.T

abbrev Jobs (τ : Domain) := Pool τ.T

abbrev Toks (τ : Domain) := List (Token τ)

inductive Req (τ : Domain) : Port → Type where
  -- AVL and assembly
  | first (h : Heap τ) (n : Nat) (p : Ptr τ) (a : Nat) : Req τ .first
  | border (h : Heap τ) (right : Bool) (n : Nat) (p : Ptr τ) : Req τ .border
  | meld (h : Heap τ) (k : Point τ) (n : Nat) (p : Ptr τ) (q : Ptr τ) : Req τ .rope
  | clip (h : Heap τ) (right : Bool) (k : Point τ) (n : Nat) (p : Ptr τ) : Req τ .rope
  | merge (h : Heap τ) (k : Point τ) (p : Ptr τ) (q : Ptr τ) : Req τ .rope
  | dye (h : Heap τ) (right : Bool) (p : Two τ) (v : Value τ) : Req τ .rope
  | spread (h : Heap τ) (k : Point τ) (p : Two τ) (q : Two τ) (v : Value τ) : Req τ .rope
  | mask (h : Heap τ) (k : Point τ) (p : Two τ) (q : Two τ) : Req τ .rope
  | fuse (h : Heap τ) (k : Point τ) (p : Two τ) (q : Two τ) : Req τ .panel
  | slice (h : Heap τ) (right : Bool) (k : Point τ) (s : Sources τ) : Req τ .source
  | assemble (h : Heap τ) (m : Plan τ) (s : Sources τ) : Req τ .panel
  -- Searches
  | point (h : Heap τ) (x : Point τ) (n : Nat) (p : Ptr τ) : Req τ .tag
  | inverse (h : Heap τ) (k : Nat) (z : Point τ) (n : Nat) (p : Ptr τ) (a : Point τ) : Req τ .key
  | suffix (h : Heap τ) (x : Point τ) (n : Nat) (p : Ptr τ) (a : Tag τ) : Req τ .tag
  | prefixPart (h : Heap τ) (x : Point τ) (n : Nat) (p : Ptr τ) (a : Tag τ) : Req τ .tag
  | span (h : Heap τ) (x : Point τ) (y : Point τ) (n : Nat) (p : Ptr τ) : Req τ .tag
  | locate (h : Heap τ) (x : Point τ) (n : Nat) (p : Ptr τ) : Req τ .maybe
  | earlier (h : Heap τ) (y : Point τ) (n : Nat) (p : Ptr τ) (a : Point τ) : Req τ .key
  | tall (h : Heap τ) (p : Ptr τ) (q : Ptr τ) : Req τ .flag
  | observe (h : Heap τ) (t : Ptr τ) (s : Ptr τ) (x : Point τ) : Req τ .value
  | seek (h : Heap τ) (u : Window τ) (k : Nat) (z : Point τ) : Req τ .key
  | ask (h : Heap τ) (u : Window τ) (a : Point τ) (b : Point τ) (i : Value τ) (j : Value τ) : Req τ .maybe
  | probe (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) : Req τ .maybe
  | both (h : Heap τ) (u : Window τ) (v : Window τ) (c : Nat) (k : Nat) (z : Point τ) : Req τ .key
  | joinTest (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) : Req τ .choice
  | changeTest (h : Heap τ) (u : Window τ) (v : Window τ) (old : Ptr τ) (y : Point τ) (a : Point τ) (b : Point τ) : Req τ .choice
  -- Batching
  | emit (h : Heap τ) (test : Test τ) (n : Nat) (a : Point τ) (b : Point τ) (rest : Commands τ) : Req τ .batch
  | send (h : Heap τ) (a : Point τ) (n : Nat) (p : Ptr τ) (rest : Commands τ) : Req τ .batch
  | plan (d : Nat) (n : Nat) (xs : Commands τ) : Req τ .median
  | compile (h : Heap τ) (s : Sources τ) (copy : Bool) (xs : Batch τ) : Req τ .table
  | repair (h : Heap τ) (w : Params) (x : Point τ) (s : Sources τ) (test : Test τ) (yes : Bool) : Req τ .table
  | copy (g : Heap τ) (h : Heap τ) (m : Two τ) (base : Ptr τ) : Req τ .table
  -- Spatial regions
  | append (xs : Jobs τ) (ys : Jobs τ) : Req τ .jobs
  | enumerate (h : Heap τ) (n : Nat) (p : Ptr τ) : Req τ .jobs
  | partition (x : Token τ) (xs : Jobs τ) : Req τ .halves
  | construct (w : Params) (z : Fence τ) (t : Tree τ) (h : Heap τ) (xs : Jobs τ) (s : Base τ) : Req τ .region
  | rejoin (w : Params) (z : Fence τ) (x : Token τ) (h : Heap τ) (old : Rgn τ) (s : Base τ) (l : Rgn τ) (r : Rgn τ) (y : Point τ) (size : Nat) : Req τ .revision
  | revise (w : Params) (z : Fence τ) (i : J τ) (t : Tree τ) (h : Heap τ) (u : Rgn τ) (s : Base τ) : Req τ .revision
  | move (w : Params) (z : Fence τ) (path : Path) (t : Tree τ) (h : Heap τ) (u : Rgn τ) (s : Base τ) : Req τ .region
  | sweep (g : Heap τ) (t : Tree τ) (h : Heap τ) (u : Rgn τ) (s : Base τ) : Req τ .region
  -- Frames
  | owns (h : Heap τ) (i : J τ) (t : Tree τ) (p : Ptr τ) : Req τ .flag
  | collect (h : Heap τ) (n : Nat) (p : Ptr τ) : Req τ .jobs
  | reframe (w : Params) (path : Path) (t : Tree τ) (h : Heap τ) (n : Nat) (p : Ptr τ) : Req τ .stack
  | evacuate (t : Tree τ) (g : Heap τ) (h : Heap τ) (n : Nat) (p : Ptr τ) : Req τ .stack
  | pop (w : Params) (t : Tree τ) (i : J τ) (h : Heap τ) (n : Nat) (p : Ptr τ) : Req τ .stack
  | push (w : Params) (t : Tree τ) (h : Heap τ) (r : Nat) (xs : Jobs τ) (p : Ptr τ) : Req τ .stack
  | carry (w : Params) (t : Tree τ) (h : Heap τ) (r : Nat) (xs : Jobs τ) (n : Nat) (p : Ptr τ) : Req τ .stack
  -- Spatial tree and handle dictionary
  | lookup (s : Slots τ) (d : Nat) (k : Nat) : Req τ .item
  | assign (s : Slots τ) (v : Option (J τ)) (d : Nat) (k : Nat) : Req τ .slots
  | tabulate (w : Params) (xs : Jobs τ) : Req τ .slots
  | bisect (d : Nat) (xs : Jobs τ) : Req τ .halves
  | weave (xs : Jobs τ) (ys : Jobs τ) : Req τ .jobs
  | sort (d : Nat) (xs : Jobs τ) : Req τ .jobs
  | map (xs : Jobs τ) : Req τ .tokens
  | split (d : Nat) (xs : Toks τ) : Req τ .split
  | select (d : Nat) (xs : Toks τ) : Req τ .tree
  | flatten (t : Tree τ) : Req τ .tokens
  | concat (xs : Toks τ) (ys : Toks τ) : Req τ .tokens
  | inject (x : Token τ) (xs : Toks τ) : Req τ .tokens
  | replace (t : Tree τ) (x : Token τ) : Req τ .tree
  | insert (x : Token τ) (t : Tree τ) : Req τ .moved
  | retire (t : Tree τ) (path : Path) : Req τ .number
  | setup (w : Params) (xs : Jobs τ) : Req τ .setup
  | route (w : Params) (t : Tree τ) (s : Slots τ) (i : J τ) : Req τ .routed
  -- Transactions
  | stage (w : Params) (h : Heap τ) (s : Ctl τ) (e : Edit τ.T) : Req τ .operation
  | build (w : Params) (xs : Jobs τ) : Req τ .operation
  | reset (w : Params) (g : Heap τ) (u : Ctl τ) : Req τ .operation
  | refresh (g : Heap τ) (u : Ctl τ) : Req τ .operation
  | width (n : Nat) (d : Nat) : Req τ .depth
  | read (h : Heap τ) (p : Ptr τ) : Req τ .number
  | init (w : Params) (xs : Jobs τ) : Req τ .finished
  | edit (w : Params) (s : Phys.State τ) (e : Edit τ.T) : Req τ .finished
  | query (s : Phys.State τ) : Req τ .number

def Req.buffers {k : Port} : Req τ k → Nat
  | .assemble _ m _ => planCells m
  | .emit _ _ _ _ _ rest => rest.length
  | .send _ _ _ _ rest => rest.length
  | .plan _ _ xs => xs.length
  | .compile _ _ _ xs => xs.actions.length
  | .append xs ys => xs.length+ys.length
  | .partition _ xs => xs.length
  | .construct _ _ _ _ xs _ => xs.length
  | .push _ _ _ _ xs _ => xs.length
  | .carry _ _ _ _ xs _ _ => xs.length
  | .tabulate _ xs => xs.length
  | .bisect _ xs => xs.length
  | .weave xs ys => xs.length+ys.length
  | .sort _ xs => xs.length
  | .map xs => xs.length
  | .split _ xs => xs.length
  | .select _ xs => xs.length
  | .concat xs ys => xs.length+ys.length
  | .inject _ xs => xs.length
  | .setup _ xs => xs.length
  | .build _ xs => xs.length
  | .init _ xs => xs.length
  | _ => 0

inductive Frame (τ : Domain) : Port → Port → Type where
  -- AVL and assembly
  | boundary (k : Point τ) : Frame τ .border .border
  | balanceL (k : Point τ) (p : Ptr τ) : Frame τ .rope .rope
  | balanceR (k : Point τ) (p : Ptr τ) : Frame τ .rope .rope
  | increase (n : Nat) : Frame τ .rope .rope
  | clipJoin (right : Bool) (k : Point τ) (p : Ptr τ) : Frame τ .rope .rope
  | seam (h : Heap τ) (k : Point τ) (p : Ptr τ) (q : Ptr τ) : Frame τ .first .rope
  | cross (h : Heap τ) (p : Ptr τ) (q : Ptr τ) (n : Nat) : Frame τ .border .rope
  | trimmed (k : Point τ) (p : Ptr τ) (n : Nat) : Frame τ .rope .rope
  | fill (h : Heap τ) (right : Bool) (p : Two τ) (v : Value τ) : Frame τ .border .rope
  | dyed (right : Bool) (k : Point τ) (v : Value τ) (n : Nat) : Frame τ .rope .rope
  | coat (k : Point τ) (q : Two τ) (v : Value τ) : Frame τ .rope .rope
  | coated (k : Point τ) (p : Ptr τ) (n : Nat) : Frame τ .rope .rope
  | sampleMask (h : Heap τ) (k : Point τ) (p : Two τ) (q : Two τ) : Frame τ .first .rope
  | selected (h : Heap τ) (k : Point τ) (p : Two τ) (q : Two τ) (a : Tag τ) (n : Nat) : Frame τ .first .rope
  | fuseFull (k : Point τ) (p : Two τ) (q : Two τ) : Frame τ .rope .panel
  | fuseMask (full : Ptr τ) (n : Nat) : Frame τ .rope .panel
  | sliceFull (right : Bool) (k : Point τ) (mask : Ptr τ) (base : Ptr τ) : Frame τ .rope .source
  | sliceMask (right : Bool) (k : Point τ) (full : Ptr τ) (base : Ptr τ) (n : Nat) : Frame τ .rope .source
  | sliceBase (mask : Ptr τ) (full : Ptr τ) (n : Nat) : Frame τ .rope .source
  | halfL (k : Point τ) (l : Plan τ) (r : Plan τ) (s : Sources τ) : Frame τ .source .panel
  | halfR (k : Point τ) (l : Plan τ) (r : Plan τ) (left : Sources τ) (n : Nat) : Frame τ .source .panel
  | assembledL (k : Point τ) (r : Plan τ) (other : Sources τ) (n : Nat) : Frame τ .panel .panel
  | assembledR (k : Point τ) (left : Two τ) (n : Nat) : Frame τ .panel .panel
  | united (n : Nat) : Frame τ .panel .panel
  -- Search
  | suffix (h : Heap τ) (y : Point τ) (n : Nat) (p : Ptr τ) : Frame τ .tag .tag
  | pick (v : Tag τ) : Frame τ .tag .tag
  | firstHit (h : Heap τ) (p : Ptr τ) (q : Ptr τ) : Frame τ .maybe .flag
  | isSome : Frame τ .maybe .flag
  | atPoint (h : Heap τ) (s : Ptr τ) (x : Point τ) : Frame τ .tag .value
  | atJob (x : Point τ) : Frame τ .maybe .value
  | threshold (h : Heap τ) (s : Ptr τ) (k : Nat) (z : Point τ) : Frame τ .key .key
  | later (a : Point τ) : Frame τ .key .key
  | filter (k : Point τ) : Frame τ .maybe .maybe
  | last : Frame τ .tag .maybe
  | probeFirst (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) : Frame τ .value .maybe
  | probeSecond (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) (i : Value τ) : Frame τ .value .maybe
  | probeHit (h : Heap τ) (v : Window τ) (x : Point τ) (y : Point τ) : Frame τ .maybe .maybe
  | probeValue : Frame τ .value .maybe
  | probeL (h : Heap τ) (v : Window τ) (x : Point τ) (y : Point τ) : Frame τ .value .maybe
  | probeR (h : Heap τ) (v : Window τ) (x : Point τ) (y : Point τ) (i : Value τ) : Frame τ .value .maybe
  | both (h : Heap τ) (u : Window τ) (c : Nat) : Frame τ .key .key
  | joinL (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) : Frame τ .value .choice
  | joinR (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) (l : Value τ) : Frame τ .value .choice
  | joinX (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) (l : Value τ) (r : Value τ) : Frame τ .value .choice
  | joinY (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) (l : Value τ) (r : Value τ) (p : Value τ) : Frame τ .value .choice
  | joinHit (h : Heap τ) (u : Window τ) (v : Window τ) (c : Nat) (s : Value τ) (t : Value τ) : Frame τ .maybe .choice
  | splitOn : Frame τ .key .choice
  | changeL (h : Heap τ) (u : Window τ) (v : Window τ) (old : Ptr τ) (y : Point τ) (a : Point τ) (b : Point τ) : Frame τ .tag .choice
  | changeR (h : Heap τ) (u : Window τ) (v : Window τ) (old : Ptr τ) (y : Point τ) (a : Point τ) (b : Point τ) (l : Value τ) : Frame τ .tag .choice
  -- Batching
  | choice (h : Heap τ) (test : Test τ) (n : Nat) (a : Point τ) (b : Point τ) (rest : Commands τ) : Frame τ .choice .batch
  | emitR (h : Heap τ) (test : Test τ) (n : Nat) (a : Point τ) (k : Point τ) : Frame τ .batch .batch
  | emitL (r : Nat) : Frame τ .batch .batch
  | sendR (h : Heap τ) (a : Point τ) (n : Nat) (p : Ptr τ) : Frame τ .batch .batch
  | sendL (r : Nat) (d : Nat) : Frame τ .batch .batch
  | planL (d : Nat) (n : Nat) : Frame τ .median .median
  | planR (k : Point τ) (l : Plan τ) (d : Nat) : Frame τ .median .median
  | planned (h : Heap τ) (s : Sources τ) (copy : Bool) (time : Nat) : Frame τ .median .table
  | compiled (copy : Bool) (time : Nat) (ticks : Nat) : Frame τ .panel .table
  | compile (h : Heap τ) (s : Sources τ) (copy : Bool) : Frame τ .batch .table
  -- Region
  | cons (i : J τ) : Frame τ .jobs .jobs
  | listedL (h : Heap τ) (n : Nat) (p : Ptr τ) : Frame τ .jobs .jobs
  | listedR (xs : Jobs τ) : Frame τ .jobs .jobs
  | partition (i : J τ) (left : Bool) : Frame τ .halves .halves
  | divide (w : Params) (z : Fence τ) (x : Token τ) (l : Tree τ) (r : Tree τ) (h : Heap τ) (s : Base τ) : Frame τ .halves .region
  | madeL (w : Params) (z : Fence τ) (x : Token τ) (r : Tree τ) (ys : Jobs τ) (base : Ptr τ) (s : Base τ) : Frame τ .region .region
  | madeR (w : Params) (z : Fence τ) (x : Token τ) (l : Rgn τ) (base : Ptr τ) (d : Nat) : Frame τ .region .region
  | height (w : Params) (z : Fence τ) (x : Token τ) (h : Heap τ) (l : Rgn τ) (r : Rgn τ) (base : Ptr τ) (d : Nat) : Frame τ .flag .region
  | makeNode (x : Token τ) (l : Rgn τ) (r : Rgn τ) (d : Nat) : Frame τ .table .region
  | newHeight (w : Params) (z : Fence τ) (x : Token τ) (h : Heap τ) (a : Two τ) (base : Ptr τ) (l : Rgn τ) (r : Rgn τ) (y : Point τ) (size : Nat) : Frame τ .flag .revision
  | repaired (x : Token τ) (l : Rgn τ) (r : Rgn τ) (y : Point τ) (size : Nat) : Frame τ .table .revision
  | editL (h : Heap τ) (w : Params) (z : Fence τ) (x : Token τ) (old : Rgn τ) (s : Base τ) (right : Rgn τ) : Frame τ .revision .revision
  | editPoint (w : Params) (z : Fence τ) (x : Token τ) (h : Heap τ) (old : Rgn τ) (s : Base τ) (l : Rgn τ) (r : Rgn τ) (d : Nat) : Frame τ .value .revision
  | editR (w : Params) (z : Fence τ) (x : Token τ) (old : Rgn τ) (s : Base τ) (left : Rgn τ) : Frame τ .revision .revision
  | rebuild (w : Params) (z : Fence τ) (t : Tree τ) (h : Heap τ) (s : Base τ) : Frame τ .jobs .region
  | moveL (x : Token τ) (old : Two τ) (right : Rgn τ) : Frame τ .region .region
  | moveR (x : Token τ) (old : Two τ) (left : Rgn τ) : Frame τ .region .region
  | sweepL (g : Heap τ) (x : Token τ) (r : Tree τ) (old : Two τ) (rest : Rgn τ) (base : Ptr τ) (s : Base τ) : Frame τ .region .region
  | sweepR (g : Heap τ) (x : Token τ) (old : Two τ) (base : Ptr τ) (left : Rgn τ) (d : Nat) : Frame τ .region .region
  -- Frames
  | collected (h : Heap τ) (n : Nat) (p : Ptr τ) : Frame τ .jobs .jobs
  | reframed (w : Params) (path : Path) (t : Tree τ) (rank : Nat) (old : Rgn τ) : Frame τ .stack .stack
  | saved (rank : Nat) (p : Ptr τ) (d : Nat) : Frame τ .region .stack
  | evacuated (g : Heap τ) (t : Tree τ) (rank : Nat) (old : Rgn τ) : Frame τ .stack .stack
  | found (w : Params) (t : Tree τ) (i : J τ) (h : Heap τ) (n : Nat) (p : Ptr τ) (rank : Nat) (old : Rgn τ) : Frame τ .flag .stack
  | popped (w : Params) (t : Tree τ) (i : J τ) (rank : Nat) (old : Rgn τ) : Frame τ .stack .stack
  | updated (rank : Nat) (p : Ptr τ) (d : Nat) : Frame τ .revision .stack
  | carryJobs (w : Params) (t : Tree τ) (h : Heap τ) (r : Nat) (xs : Jobs τ) (n : Nat) (p : Ptr τ) : Frame τ .jobs .stack
  | carryNext (w : Params) (t : Tree τ) (h : Heap τ) (r : Nat) (n : Nat) (p : Ptr τ) : Frame τ .jobs .stack
  -- Host
  | assignL (s : Slots τ) : Frame τ .slots .slots
  | assignR (s : Slots τ) : Frame τ .slots .slots
  | tabulate (w : Params) (i : J τ) : Frame τ .slots .slots
  | bisect (i : J τ) : Frame τ .halves .halves
  | cut (d : Nat) : Frame τ .halves .jobs
  | sortL (d : Nat) (ys : Jobs τ) : Frame τ .jobs .jobs
  | sortR (xs : Jobs τ) : Frame τ .jobs .jobs
  | map (x : Token τ) : Frame τ .tokens .tokens
  | split (x : Token τ) : Frame τ .split .split
  | select (d : Nat) : Frame τ .split .tree
  | selectL (d : Nat) (x : Token τ) (ys : Toks τ) : Frame τ .tree .tree
  | selectR (x : Token τ) (l : Tree τ) : Frame τ .tree .tree
  | flatL (x : Token τ) (r : Tree τ) : Frame τ .tokens .tokens
  | flatR (xs : Toks τ) (x : Token τ) : Frame τ .tokens .tokens
  | inject (x : Token τ) : Frame τ .tokens .tree
  | replaced : Frame τ .tokens .tree
  | inserted : Frame τ .tree .moved
  | insertL (y : Token τ) (r : Tree τ) : Frame τ .moved .moved
  | insertR (y : Token τ) (l : Tree τ) : Frame τ .moved .moved
  | retire (r : Tree τ) : Frame τ .number .number
  | sorted (w : Params) (xs : Jobs τ) : Frame τ .jobs .setup
  | keys (w : Params) (xs : Jobs τ) : Frame τ .tokens .setup
  | spatial (w : Params) (xs : Jobs τ) : Frame τ .tree .setup
  | dictionary (t : Tree τ) : Frame τ .slots .setup
  | insertedAt (w : Params) (t : Tree τ) (s : Slots τ) (i : J τ) : Frame τ .moved .routed
  | retired (w : Params) (s : Slots τ) (i : J τ) (t : Tree τ) (path : Path) : Frame τ .number .routed
  | assigned (t : Tree τ) (path : Path) : Frame τ .slots .routed
  -- Transactions
  | routed (w : Params) (h : Heap τ) (p : Ptr τ) (i : J τ) : Frame τ .routed .operation
  | located (w : Params) (h : Heap τ) (c : Ctl τ) : Frame τ .item .operation
  | removed (w : Params) (t : Tree τ) (h : Heap τ) (p : Ptr τ) (i : J τ) : Frame τ .slots .operation
  | ready (w : Params) (t : Tree τ) (s : Slots τ) (xs : Jobs τ) (path : Path) : Frame τ .stack .operation
  | final (t : Tree τ) (s : Slots τ) (d : Nat) : Frame τ .stack .operation
  | setup (w : Params) (xs : Jobs τ) : Frame τ .setup .operation
  | opened (t : Tree τ) (s : Slots τ) (rank : Nat) : Frame τ .region .operation
  | reset (w : Params) : Frame τ .jobs .operation
  | refresh (t : Tree τ) (s : Slots τ) : Frame τ .stack .operation
  | width : Frame τ .depth .depth
  | report : Frame τ .value .number
  | started (w : Params) (xs : Jobs τ) : Frame τ .depth .finished
  | staged (w : Params) (s : Phys.State τ) (e : Edit τ.T) : Frame τ .depth .finished
  | start : Frame τ .operation .finished
  | settle (w : Params) (age : Nat) (seed : Nat) (delta : Nat) : Frame τ .operation .finished
  | install (age : Nat) (dropped : Nat) (mid : Ctl τ) (retired : Bool) : Frame τ .operation .finished
  | finish (h : Heap τ) (c : Ctl τ) (age : Nat) (seed : Nat) (delta : Nat) (dropped : Nat) (mid : Ctl τ) (retired : Bool) : Frame τ .number .finished

def Frame.buffers {a b : Port} : Frame τ a b → Nat
  | .halfL _ l r _ => planCells l+planCells r
  | .halfR _ l r _ _ => planCells l+planCells r
  | .assembledL _ r _ _ => planCells r
  | .choice _ _ _ _ _ rest => rest.length
  | .planR _ l _ => planCells l
  | .listedR xs => xs.length
  | .madeL _ _ _ _ ys _ _ => ys.length
  | .carryJobs _ _ _ _ xs _ _ => xs.length
  | .sortL _ ys => ys.length
  | .sortR xs => xs.length
  | .selectL _ _ ys => ys.length
  | .flatR xs _ => xs.length
  | .sorted _ xs => xs.length
  | .keys _ xs => xs.length
  | .spatial _ xs => xs.length
  | .retired _ _ _ _ path => path.length
  | .assigned _ path => path.length
  | .ready _ _ _ xs path => xs.length+path.length
  | .setup _ xs => xs.length
  | .started _ xs => xs.length
  | _ => 0

/- A fixed first-order dispatcher. There are no functional callbacks
among requests, return frames or result records. -/

inductive Instr (τ : Domain) : Port → Type where
  | ret {a} (v : Payload τ a) : Instr τ a
  | go {a} (q : Req τ a) : Instr τ a
  | push {a b} (q : Req τ a) (k : Frame τ a b) : Instr τ b

structure Code (τ : Domain) where
  dispatch : ∀ {a}, Req τ a → Instr τ a
  resume : ∀ {a b}, Frame τ a b → Payload τ a → Instr τ b

variable {a b d : Port}

/-- The continuation is a linked stack, with the same finite frame
layouts at every depth. -/

inductive Stack (τ : Domain) (r : Port) : Port → Type where
  | empty : Stack τ r r
  | more {i j} (k : Frame τ i j) (s : Stack τ r j) : Stack τ r i

inductive Config (τ : Domain) (r : Port) where
  | live {i} (x : Instr τ i) (s : Stack τ r i)
  | halt (value : Payload τ r)

def delivered (P : Code τ) (v : Payload τ a) : Stack τ b a → Config τ b
  | .empty => .halt v
  | .more k s => .live (P.resume k v) s

def next (P : Code τ) : Config τ b → Config τ b
  | .halt v => .halt v
  | .live (.ret v) s => delivered P v s
  | .live (.go q) s => .live (P.dispatch q) s
  | .live (.push q k) s => .live (.go q) (.more k s)

def Frame.charge (k : Frame τ a b) := 1+k.buffers

def Stack.space : {a : Port} → Stack τ b a → Nat
  | _,.empty => 0
  | _,.more k s => k.charge + s.space

def Instr.space : Instr τ a → Nat
  | .ret v => 1+resultCells a v
  | .go q => 1+q.buffers
  | .push q k => 1+q.buffers+k.charge

def scratch : Config τ a → Nat
  | .live x s => x.space+s.space
  | .halt v => resultCells a v

/-- Resource observations are folded outside the control state. -/

structure Reading (τ : Domain) (r : Port) where
  stop : Config τ r
  steps : Nat
  high : Nat

def drive (P : Code τ) : Nat → Config τ b → Nat → Nat → Reading τ b
  | 0,c,t,h => ⟨c,t,h⟩
  | _+1,.halt v,t,h => ⟨.halt v,t,h⟩
  | n+1,.live x s,t,h =>
    drive P n (next P (.live x s)) (t+1) (max h (scratch (.live x s)))

def execute (P : Code τ) (fuel : Nat) (q : Req τ a) : Reading τ a :=
  drive P fuel (.live (.go q) .empty) 0 0

def stamp (a : Op τ (Ptr τ)) (n : Nat) : Stamped τ (Ptr τ) := ⟨a.mem,a.value,n⟩

def join (h : Heap τ) (k : Point τ) (p q : Ptr τ) : Req τ .rope :=
  .meld h k (Phys.ht h p + Phys.ht h q + 1) p q

def locatePair (h : Heap τ) (p q : Ptr τ) (x : Point τ) : Req τ .maybe :=
  .locate h x (h.length+1) (if x.lt (Phys.limit h p) then p else q)

def view (h : Heap τ) (u : Window τ) (x : Point τ) : Req τ .value :=
  .observe h u.table.full u.starts x

def pickSide (h : Heap τ) (p : Ptr τ) (n : Nat) (z : Point τ) : Instr τ .choice :=
  .push (.inverse h n z (h.length+1) p .bot) .splitOn

def choose (h : Heap τ) (test : Test τ) (x y : Point τ) : Req τ .choice :=
  match test.prior with
  | none => .joinTest h test.u test.v x y
  | some (p,z) => .changeTest h test.u test.v p z x y

def top (h : Heap τ) (l r : Rgn τ) : Req τ .flag :=
  .tall h l.main.starts r.main.starts

def returnParent (h : Heap τ) (x : Token τ) (m : Two τ) (l r : Rgn τ) (n : Nat) :
    Instr τ .region :=
  let y := Phys.parent h x m l r
  .ret ⟨y.mem,⟨y.value,n⟩⟩

def returnStack (h : Heap τ) (rank : Nat) (a : Rgn τ) (p : Ptr τ) (d : Nat) :
    Instr τ .stack :=
  let m := Phys.save h rank a p
  .ret ⟨m.mem,⟨m.value,d⟩⟩

def before (i j : J τ) := decide (finish i ≤ finish j)

def parameters (w : Params) (d : Nat) : Params :=
  if fit : w.n ≤ 2^d then ⟨w.n,d,w.pos,fit⟩ else w

def finishWith (u : Built τ (Packet (Ctl τ))) (age seed delta dropped : Nat)
    (mid : Ctl τ) (retired : Bool) : Instr τ .finished :=
  .push (.read u.mem u.value.out.stack)
    (.finish u.mem u.value.out age seed delta dropped mid retired)

namespace Handbook
set_option maxHeartbeats 4000000
def dispatch : {a : Port} → Req τ a → Instr τ a
  | _,.first h n p a => (match n with | 0 => .ret (Phys.edge h p,a+1) | n+1 => (match Phys.peek h p with | .run v => .ret (v,a+1) | .node _ _ _ _ l _ => .go (.first h n l (a+1))))
  | _,.border h right n p => (match n with | 0 => .ret (none,1) | n+1 => (match Phys.peek h p with | .run _ => .ret (none,1) | .node _ _ _ k l r => .push (.border h right n (if right then r else l)) (.boundary k)))
  | _,.meld h k n p q => (match n with | 0 => .ret (stamp (Phys.fork h k p q) 1) | n+1 => if Phys.ht h q+1 < Phys.ht h p then (match Phys.peek h p with | .node _ _ _ x u v => .push (.meld h k n v q) (.balanceL x u) | _ => .ret (stamp (Phys.fork h k p q) 1)) else if Phys.ht h p+1 < Phys.ht h q then (match Phys.peek h q with | .node _ _ _ x u v => .push (.meld h k n p u) (.balanceR x v) | _ => .ret (stamp (Phys.fork h k p q) 1)) else .ret (stamp (Phys.fork h k p q) 1))
  | _,.clip h right k n p => (match n with | 0 => .ret ⟨h,p,1⟩ | n+1 => (match Phys.peek h p with | .run _ => .ret ⟨h,p,1⟩ | .node _ _ _ x l r => if right then if x.lt k then .push (.clip h true k n r) (.increase 1) else if k.lt x then .push (.clip h true k n l) (.clipJoin true x r) else .ret ⟨h,r,1⟩ else if k.lt x then .push (.clip h false k n l) (.increase 1) else if x.lt k then .push (.clip h false k n r) (.clipJoin false x l) else .ret ⟨h,l,1⟩))
  | _,.merge h k p q => .push (.first h h.length q 0) (.seam h k p q) | _,.dye h right p v => .push (.border h (!right) h.length p.full) (.fill h right p v)
  | _,.spread h k p q v => .push (.dye h false p v) (.coat k q v) | _,.mask h k p q => .push (.first h h.length q.full 0) (.sampleMask h k p q)
  | _,.fuse h k p q => .push (.merge h k p.full q.full) (.fuseFull k p q) | _,.slice h right k s => .push (.clip h right k h.length s.old.full) (.sliceFull right k s.old.mask s.base)
  | _,.assemble h m s => (match m with | .page a => .ret ⟨h,Phys.taking s a,1⟩ | .node k l r => .push (.slice h false k s) (.halfL k l r s))
  | _,.point h x n p => (match n with | 0 => .ret (Phys.edge h p) | n+1 => (match Phys.peek h p with | .run v => .ret v | .node _ _ _ k l r => if x.lt k then .go (.point h x n l) else .go (.point h x n r)))
  | _,.inverse h k z n p a => (match n with | 0 => .ret (if k = 0 ∧ a.lt z then z else a) | n+1 => (match Phys.peek h p with | .run none => .ret (if k = 0 ∧ a.lt z then z else a) | .run (some _) => .ret a | .node _ _ _ y l r => if Rope.past k z ((Phys.edge h l).getD ⟨0,y.prev⟩) then .go (.inverse h k z n l a) else .go (.inverse h k z n r y)))
  | _,.suffix h x n p a => (match n with | 0 => .ret (Rope.pick (Phys.edge h p) a) | n+1 => (match Phys.peek h p with | .run v => .ret (Rope.pick v a) | .node _ _ _ k l r => if x.lt k then .go (.suffix h x n l (Rope.pick (Phys.sample h r) a)) else .go (.suffix h x n r a)))
  | _,.prefixPart h x n p a => (match n with | 0 => .ret (Rope.pick a (Phys.edge h p)) | n+1 => (match Phys.peek h p with | .run v => .ret (Rope.pick a v) | .node _ _ _ k l r => if x.lt k then .go (.prefixPart h x n l a) else .go (.prefixPart h x n r (Rope.pick a (Phys.sample h l)))))
  | _,.span h x y n p => (match n with | 0 => .ret (Phys.edge h p) | n+1 => (match Phys.peek h p with | .run v => .ret v | .node _ _ _ k l r => if y.lt k then .go (.span h x y n l) else if x.lt k then .push (.suffix h x n l none) (.suffix h y n r) else .go (.span h x y n r)))
  | _,.locate h x n p => (match n with | 0 => .ret none | n+1 => (match Phys.peekD h p with | .blank => .ret none | .job y t => .ret (if x.lt y then some t else none) | .node _ _ l r => if x.lt (Phys.limit h l) then .go (.locate h x n l) else .go (.locate h x n r)))
  | _,.earlier h y n p a => (match n with | 0 => .ret a | n+1 => (match Phys.peekD h p with | .blank => .ret (later a .bot) | .job x t => .ret (later a (if t.lt y then x else .bot)) | .node _ k l r => if k.lt y then .go (.earlier h y n r (later a (Phys.limit h l))) else .go (.earlier h y n l a)))
  | _,.tall h p q => .push (locatePair h p q .bot) (.firstHit h p q) | _,.observe h t s x => .push (.point h x (h.length+1) t) (.atPoint h s x)
  | _,.seek h u k z => if 2 ≤ k then .go (.inverse h k z (h.length+1) u.table.full .bot) else .push (.inverse h 1 .bot (h.length+1) u.table.full .bot) (.threshold h u.starts k z)
  | _,.ask h u a b i j => if i.count = 0 then .ret none else if i.count = 1 then .push (.locate h i.last (h.length+1) u.ends) (.filter j.last) else .push (.span h a b (h.length+1) u.table.mask) .last
  | _,.probe h u v a b => .push (view h u a) (.probeFirst h u v a b) | _,.both h u v c k z => .push (.seek h v (k-c) z) (.both h u c)
  | _,.joinTest h u v a b => .push (view h u a) (.joinL h u v a b) | _,.changeTest h u v old y a b => .push (.point h a (h.length+1) old) (.changeL h u v old y a b)
  | _,.emit h test n a b rest => (match n with | 0 => .ret ⟨rest,0,0⟩ | n+1 => .push (choose h test a b) (.choice h test n a b rest))
  | _,.send h a n p rest => (match n with | 0 => .ret ⟨rest,0,1⟩ | n+1 => (match Phys.peek h p with | .run v => .ret ⟨(a,say v)::rest,1,1⟩ | .node _ _ _ k l r => .push (.send h k n r rest) (.sendR h a n l)))
  | _,.plan d n xs => (match d with | 0 => .ret ⟨.page .clear,xs,1⟩ | d+1 => if n ≤ 1 then .ret ⟨.page ((xs.head?.map Prod.snd).getD .clear),xs.tail,1⟩ else .push (.plan d (n/2) xs) (.planL d (n-n/2)))
  | _,.compile h s copy xs => .push (.plan xs.leaves xs.leaves xs.actions) (.planned h s copy xs.time)
  | _,.repair h w x s test yes => if yes then .push (.emit h test (fuel w) .bot x []) (.compile h s false) else .ret ⟨h,⟨blankPair τ,0⟩⟩
  | _,.copy g h m base => if (Phys.sample g m.full).isSome then .push (.send g .bot (g.length+1) m.mask []) (.compile h (Phys.initial base) true) else .ret ⟨h,⟨blankPair τ,0⟩⟩
  | _,.append xs ys => (match xs with | [] => .ret ys | i::is => .push (.append is ys) (.cons i))
  | _,.enumerate h n p => (match n with | 0 => .ret [] | n+1 => (match Phys.cargo h p with | .empty => .ret [] | .one i => .ret [i] | .node m l r => if m = 0 then .ret [] else .push (.enumerate h n l) (.listedL h n r)))
  | _,.partition x xs => (match xs with | [] => .ret ([],[]) | i::is => .push (.partition x is) (.partition i (leftOf x i)))
  | _,.construct w z t h xs s => (match xs with | [] => .ret ⟨h,⟨.borrow s,1⟩⟩ | i::is => (match t with | .empty => .ret ⟨h,⟨.single i,1⟩⟩ | .node _ x l r => .push (.partition x (i::is)) (.divide w z x l r h s)))
  | _,.rejoin w z x h old s l r y size => .push (top h l r) (.newHeight w z x h (old.view h).table (s.page h) l r y size)
  | _,.revise w z i t h u s => (match t with | .empty => .ret ⟨h,⟨(.borrow (.empty _),.center i.r),1⟩⟩ | .node _ x l r => if leftOf x i then .push (.revise w z i l h (u.left h) (s.left h)) (.editL h w z x u s (u.right h)) else .push (.revise w (some x) i r h (u.right h) (s.right h)) (.editR w z x u s (u.left h)))
  | _,.move w z path t h u s => (match path,t with | [],_ => .push (.enumerate h (h.length+1) u.bag) (.rebuild w z t h s) | true::a,.node _ x l _ => .push (.move w z a l h (u.left h) (s.left h)) (.moveL x (u.view h).table (u.right h)) | false::a,.node _ x _ r => .push (.move w (some x) a r h (u.right h) (s.right h)) (.moveR x (u.view h).table (u.left h)) | _::_,.empty => .ret ⟨h,⟨u,1⟩⟩)
  | _,.sweep g t h u s => (match t with | .empty => (match Phys.cargo g u.bag with | .one i => .ret ⟨h,⟨.single i,1⟩⟩ | _ => .ret ⟨h,⟨.borrow s,1⟩⟩) | .node _ x l r => if Phys.count g u.bag = 0 then .ret ⟨h,⟨.borrow s,1⟩⟩ else .push (.sweep g l h (u.left g) (s.left h)) (.sweepL g x r (u.view g).table (u.right g) (s.page h) (s.right h)))
  | _,.owns h i t p => (match t with | .empty => .ret (decide (Phys.count h p ≠ 0)) | .node _ x l r => if leftOf x i then .go (.owns h i l (RAM.load h p).a) else .go (.owns h i r (RAM.load h p).b))
  | _,.collect h n p => (match n with | 0 => .ret [] | n+1 => (match Phys.peekF h p with | none => .ret [] | some b => .push (.enumerate h (h.length+1) b.patch.bag) (.collected h n b.next)))
  | _,.reframe w path t h n p => (match n with | 0 => .ret ⟨h,⟨.nil,1⟩⟩ | n+1 => (match Phys.peekF h p with | none => .ret ⟨h,⟨.nil,1⟩⟩ | some b => .push (.reframe w path t h n b.next) (.reframed w path t b.rank b.patch)))
  | _,.evacuate t g h n p => (match n with | 0 => .ret ⟨h,⟨.nil,1⟩⟩ | n+1 => (match Phys.peekF g p with | none => .ret ⟨h,⟨.nil,1⟩⟩ | some b => .push (.evacuate t g h n b.next) (.evacuated g t b.rank b.patch)))
  | _,.pop w t i h n p => (match n with | 0 => .ret ⟨h,⟨.nil,1⟩⟩ | n+1 => (match Phys.peekF h p with | none => .ret ⟨h,⟨.nil,1⟩⟩ | some b => .push (.owns h i t b.patch.bag) (.found w t i h n b.next b.rank b.patch)))
  | _,.push w t h r xs p => .push (.construct w none t h xs (Phys.current h p)) (.saved r p 0)
  | _,.carry w t h r xs n p => (match n with | 0 => .go (.push w t h r xs p) | n+1 => (match Phys.peekF h p with | none => .go (.push w t h r xs p) | some b => if b.rank = r then .push (.enumerate h (h.length+1) b.patch.bag) (.carryJobs w t h r xs n b.next) else .go (.push w t h r xs p)))
  | _,.lookup s d k => (match d with | 0 => .ret s.value | d+1 => if k < 2^d then .go (.lookup s.left d k) else .go (.lookup s.right d (k-2^d)))
  | _,.assign s v d k => (match d with | 0 => .ret (.item v) | d+1 => if k < 2^d then .push (.assign s.left v d k) (.assignL s.right) else .push (.assign s.right v d (k-2^d)) (.assignR s.left))
  | _,.tabulate w xs => (match xs with | [] => .ret .nil | i::is => .push (.tabulate w is) (.tabulate w i))
  | _,.bisect d xs => (match d,xs with | 0,_ => .ret ([],xs) | _+1,[] => .ret ([],[]) | d+1,i::is => .push (.bisect d is) (.bisect i))
  | _,.weave xs ys => (match xs,ys with | [],ys => .ret ys | xs,[] => .ret xs | x::xs,y::ys => if before x y then .push (.weave xs (y::ys)) (.cons x) else .push (.weave (x::xs) ys) (.cons y))
  | _,.sort d xs => (match d,xs with | 0,_ => .ret xs | _+1,[] => .ret [] | _+1,[x] => .ret [x] | d+1,x::y::ys => let items := x::y::ys; .push (.bisect ((items.length+1)/2) items) (.cut d))
  | _,.map xs => (match xs with | [] => .ret [] | i::is => .push (.map is) (.map (finish i)))
  | _,.split d xs => (match d,xs with | 0,_ => .ret ([],xs) | _+1,[] => .ret ([],[]) | d+1,i::is => .push (.split d is) (.split i))
  | _,.select d xs => (match d,xs with | 0,_ | _+1,[] => .ret .empty | d+1,i::is => .push (.split ((i::is).length/2) (i::is)) (.select d))
  | _,.flatten t => (match t with | .empty => .ret [] | .node _ x l r => .push (.flatten l) (.flatL x r))
  | _,.concat xs ys => (match xs with | [] => .ret ys | i::is => .push (.concat is ys) (.map i))
  | _,.inject x xs => (match xs with | [] => .ret [x] | y::ys => if x < y then .ret (x::y::ys) else .push (.inject x ys) (.map y)) | _,.replace t x => .push (.flatten t) (.inject x)
  | _,.insert x t => (match t with | .empty => .ret (.fork x .empty .empty,[]) | .node n y l r => if x < y then if 4*(l.size+1) > 3*(n+1) then .push (.replace t x) .inserted else .push (.insert x l) (.insertL y r) else if 4*(r.size+1) > 3*(n+1) then .push (.replace t x) .inserted else .push (.insert x r) (.insertR y l))
  | _,.retire t path => (match t,path with | .empty,_ => .ret 0 | .node _ _ l r,[] => .push (.retire l []) (.retire r) | .node _ _ l _,true::a => .go (.retire l a) | .node _ _ _ r,false::a => .go (.retire r a))
  | _,.setup w xs => .push (.sort xs.length xs) (.sorted w xs) | _,.route w t s i => .push (.insert (finish i) t) (.insertedAt w t s i)
  | _,.stage w h s e => (match e with | .put i => .push (.route w s.tree s.slots i) (.routed w h s.stack i) | .del k => .push (.lookup s.slots w.w k) (.located w h s))
  | _,.build w xs => .push (.setup w xs) (.setup w xs) | _,.reset w g u => .push (.collect g (g.length+1) u.stack) (.reset w)
  | _,.refresh g u => .push (.evacuate u.tree g [] (g.length+1) u.stack) (.refresh u.tree u.slots)
  | _,.width n d => (match d with | 0 => .ret 0 | d+1 => if n = 0 then .ret 0 else .push (.width (n/2) d) .width)
  | _,.read h p => let s := Phys.current h p; .push (.observe h (s.page h) s.starts .bot) .report | _,.init w xs => .push (.width w.n w.w) (.started w xs)
  | _,.edit w s e => .push (.width w.n w.w) (.staged w s e) | _,.query s => .ret s.cached
def resume : {a b : Port} → Frame τ a b → Payload τ a → Instr τ b
  | _,_,.boundary k,out => .ret (some (out.1.getD k),1+out.2) | _,_,.balanceL k p,out => .ret (stamp (Phys.balance out.mem k p out.value) (1+out.bill))
  | _,_,.balanceR k p,out => .ret (stamp (Phys.balance out.mem k out.value p) (1+out.bill)) | _,_,.increase n,out => .ret ⟨out.mem,out.value,n+out.bill⟩
  | _,_,.clipJoin right k p,out => let q := if right then join out.mem k out.value p else join out.mem k p out.value; .push q (.increase (1+out.bill))
  | _,_,.seam h k p q,out => if sameTag (Phys.edge h p) out.1 then .push (.border h false h.length q) (.cross h p q out.2) else .push (join h k p q) (.increase (1+out.2))
  | _,_,.cross h p q n,out => (match out.1 with | none => .ret ⟨h,p,1+n+out.2⟩ | some k => .push (.clip h true k h.length q) (.trimmed k p (1+n+out.2)))
  | _,_,.trimmed k p n,out => .push (join out.mem k p out.value) (.increase (n+out.bill))
  | _,_,.fill h right p v,out => (match out.1 with | none => .ret ⟨h,.flat (some v),1+out.2⟩ | some k => .push (.clip h right k h.length p.mask) (.dyed right k v out.2))
  | _,_,.dyed right k v n,out => let c := Ptr.flat (some v); let q := if right then Req.merge out.mem k c out.value else .merge out.mem k out.value c; .push q (.increase (1+n+out.bill))
  | _,_,.coat k q v,out => .push (.dye out.mem true q v) (.coated k out.value out.bill) | _,_,.coated k p n,out => .push (.merge out.mem k p out.value) (.increase (1+n+out.bill))
  | _,_,.sampleMask h k p q,out => .push (.first h h.length q.mask 0) (.selected h k p q out.1 out.2)
  | _,_,.selected h k p q a n,out => let chosen := if sameTag (Phys.edge h p.full) a then Rope.pick (Phys.edge h p.mask) out.1 else none; let task := (match chosen with | none => Req.merge h k p.mask q.mask | some v => .spread h k p q v); .push task (.increase (1+n+out.2))
  | _,_,.fuseFull k p q,out => .push (.mask out.mem k p q) (.fuseMask out.value out.bill) | _,_,.fuseMask full n,out => .ret ⟨out.mem,⟨out.value,full⟩,1+n+out.bill⟩
  | _,_,.sliceFull right k mask base,out => .push (.clip out.mem right k out.mem.length mask) (.sliceMask right k out.value base out.bill)
  | _,_,.sliceMask right k full base n,out => .push (.clip out.mem right k out.mem.length base) (.sliceBase out.value full (1+n+out.bill))
  | _,_,.sliceBase mask full n,out => .ret ⟨out.mem,⟨⟨mask,full⟩,out.value⟩,n+out.bill⟩ | _,_,.halfL k l r s,out => .push (.slice out.mem true k s) (.halfR k l r out.value out.bill)
  | _,_,.halfR k l r left n,out => .push (.assemble out.mem l left) (.assembledL k r out.value (1+n+out.bill))
  | _,_,.assembledL k r other n,out => .push (.assemble out.mem r other) (.assembledR k out.value (n+out.bill))
  | _,_,.assembledR k left n,out => .push (.fuse out.mem k left out.value) (.united (n+out.bill)) | _,_,.united n,out => .ret ⟨out.mem,out.value,n+out.bill⟩
  | _,_,.suffix h y n p,out => .push (.prefixPart h y n p none) (.pick out) | _,_,.pick v,out => .ret (Rope.pick v out)
  | _,_,.firstHit h p q,out => (match out with | none => .ret false | some x => .push (locatePair h p q x) .isSome) | _,_,.isSome,out => .ret out.isSome
  | _,_,.atPoint h s x,out => (match out with | some v => .ret v | none => .push (.locate h x (h.length+1) s) (.atJob x))
  | _,_,.atJob x,out => (match out with | none => .ret ⟨0,x⟩ | some y => .ret ⟨1,y⟩)
  | _,_,.threshold h s k z,out => if k = 0 then .ret (later out (later (Phys.limit h s) z)) else .push (.earlier h z (h.length+1) s .bot) (.later out) | _,_,.later a,out => .ret (later a out)
  | _,_,.filter k,out => .ret (out.filter (fun t => !(k.lt t))) | _,_,.last,out => .ret (out.map Value.last) | _,_,.probeFirst h u v a b,out => .push (view h u b) (.probeSecond h u v a b out)
  | _,_,.probeSecond h u v a b i,out => .push (.ask h u a b i out) (.probeHit h v i.last out.last)
  | _,_,.probeHit h v x y,out => (match out with | some k => .push (view h v k) .probeValue | none => .push (view h v x) (.probeL h v x y)) | _,_,.probeValue,out => .ret (some out.last)
  | _,_,.probeL h v x y,out => .push (view h v y) (.probeR h v x y out) | _,_,.probeR h v x y i,out => .go (.ask h v x y i out) | _,_,.both h u c,out => .go (.seek h u c out)
  | _,_,.joinL h u v a b,out => .push (view h u b) (.joinR h u v a b out)
  | _,_,.joinR h u v a b l,out => if l.count ≠ out.count then .push (.seek h u out.count .bot) .splitOn else .push (view h v l.last) (.joinX h u v a b l out)
  | _,_,.joinX h u v a b l r,out => .push (view h v r.last) (.joinY h u v a b l r out)
  | _,_,.joinY h u v a b l r p,out => let s := p.add l.count; let t := out.add r.count; if s.count ≠ t.count then .push (.both h u v l.count t.count .bot) .splitOn else if s.count < 2 then .ret (.use .clear) else .push (.probe h u v a b) (.joinHit h u v l.count s t)
  | _,_,.joinHit h u v c s t,out => (match out with | none => .ret (.use .clear) | some y => if s.last = t.last then .ret (.use (.paint s)) else .push (.both h u v c s.count (Tick.crossPoint s y)) .splitOn)
  | _,_,.splitOn,out => .ret (.cut out) | _,_,.changeL h u v old y a b,out => .push (.point h b (h.length+1) old) (.changeR h u v old y a b (out.getD ⟨0,a⟩))
  | _,_,.changeR h u v old y a b l,out => let r := out.getD ⟨0,b⟩; if l.count < 2 then .ret (.use .clear) else if r.count < 2 then pickSide h old 1 .bot else if l.count ≠ r.count then pickSide h old r.count .bot else if ¬y.lt l.last = true ∧ ¬r.last.lt y = true then if l.last = r.last then .go (.joinTest h u v a b) else pickSide h old l.count (Tick.crossPoint l y) else .ret (.use .keep)
  | _,_,.choice h test n a b rest,out => (match out with | .use c => .ret ⟨(a,c)::rest,1,0⟩ | .cut k => .push (.emit h test n k b rest) (.emitR h test n a k))
  | _,_,.emitR h test n a k,out => .push (.emit h test n a k.prev out.actions) (.emitL out.leaves) | _,_,.emitL r,out => .ret ⟨out.actions,out.leaves+r,0⟩
  | _,_,.sendR h a n p,out => .push (.send h a n p out.actions) (.sendL out.leaves out.time) | _,_,.sendL r d,out => .ret ⟨out.actions,out.leaves+r,1+out.time+d⟩
  | _,_,.planL d n,out => .push (.plan d n out.rest) (.planR (firstKey out.rest) out.plan out.ticks) | _,_,.planR k l d,out => .ret ⟨.node k l out.plan,out.rest,d+out.ticks+1⟩
  | _,_,.planned h s copy time,out => .push (.assemble h out.plan s) (.compiled copy time out.ticks)
  | _,_,.compiled copy time ticks,out => let size := if copy then 1+time+ticks+out.bill else 1+2*ticks+out.bill; .ret ⟨out.mem,⟨out.value,size⟩⟩
  | _,_,.compile h s copy,out => .go (.compile h s copy out) | _,_,.cons i,out => .ret (i::out) | _,_,.listedL h n p,out => .push (.enumerate h n p) (.listedR out)
  | _,_,.listedR xs,out => .go (.append xs out) | _,_,.partition i left,out => if left then .ret (i::out.1,out.2) else .ret (out.1,i::out.2)
  | _,_,.divide w z x l r h s,out => .push (.construct w z l h out.1 (s.left h)) (.madeL w z x r out.2 (s.page h) (s.right h))
  | _,_,.madeL w z x r ys base s,out => .push (.construct w (some x) r out.mem ys s) (.madeR w z x out.value.out base out.value.heap)
  | _,_,.madeR w z x l base d,out => .push (top out.mem l out.value.out) (.height w z x out.mem l out.value.out base (1+d+out.value.heap))
  | _,_,.height w z x h l r base d,out => let test : Test τ := ⟨l.view h,r.view h,none⟩; .push (.repair h w (bound z) (Phys.initial base) test out) (.makeNode x l r d)
  | _,_,.makeNode x l r d,out => returnParent out.mem x out.value.out l r (d+out.value.heap)
  | _,_,.newHeight w z x h a base l r y size,out => let test : Test τ := ⟨l.view h,r.view h,some (a.full,y)⟩; .push (.repair h w (bound z) ⟨a,base⟩ test out) (.repaired x l r y size)
  | _,_,.repaired x l r y size,out => let node := Phys.parent out.mem x out.value.out l r; .ret ⟨node.mem,⟨(node.value,y),1+size+out.value.heap⟩⟩
  | _,_,.editL h w z x old s right,out => .push (view h (right.view h) out.value.out.2) (.editPoint w z x out.mem old s out.value.out.1 right out.value.heap)
  | _,_,.editPoint w z x h old s l r d,out => .go (.rejoin w z x h old s l r out.last d)
  | _,_,.editR w z x old s left,out => .go (.rejoin w z x out.mem old s left out.value.out.1 out.value.out.2 out.value.heap) | _,_,.rebuild w z t h s,out => .go (.construct w z t h out s)
  | _,_,.moveL x old right,out => returnParent out.mem x old out.value.out right (1+out.value.heap)
  | _,_,.moveR x old left,out => returnParent out.mem x old left out.value.out (1+out.value.heap)
  | _,_,.sweepL g x r old rest base s,out => .push (.sweep g r out.mem rest s) (.sweepR g x old base out.value.out out.value.heap)
  | _,_,.sweepR g x old base left d,out => .push (.copy g out.mem old base) (.makeNode x left out.value.out (1+d+out.value.heap))
  | _,_,.collected h n p,out => .push (.collect h n p) (.listedR out)
  | _,_,.reframed w path t rank old,out => .push (.move w none path t out.mem old (Phys.current out.mem out.value.out)) (.saved rank out.value.out out.value.heap)
  | _,_,.saved rank p d,out => returnStack out.mem rank out.value.out p (1+out.value.heap+d)
  | _,_,.evacuated g t rank old,out => .push (.sweep g t out.mem old (Phys.current out.mem out.value.out)) (.saved rank out.value.out out.value.heap)
  | _,_,.found w t i h n p rank old,out => if out then .push (.revise w none i t h old (Phys.current h p)) (.updated rank p 0) else .push (.pop w t i h n p) (.popped w t i rank old)
  | _,_,.popped w t i rank old,out => .push (.revise w none i t out.mem old (Phys.current out.mem out.value.out)) (.updated rank out.value.out out.value.heap)
  | _,_,.updated rank p d,out => returnStack out.mem rank out.value.out.1 p (1+out.value.heap+d) | _,_,.carryJobs w t h r xs n p,out => .push (.append xs out) (.carryNext w t h (r+1) n p)
  | _,_,.carryNext w t h r n p,out => .go (.carry w t h r out n p) | _,_,.assignL s,out => .ret (.fork out s) | _,_,.assignR s,out => .ret (.fork s out)
  | _,_,.tabulate w i,out => .go (.assign out (some i) w.w i.key) | _,_,.bisect i,out => .ret (i::out.1,out.2) | _,_,.cut d,out => .push (.sort d out.1) (.sortL d out.2)
  | _,_,.sortL d ys,out => .push (.sort d ys) (.sortR out) | _,_,.sortR xs,out => .go (.weave xs out) | _,_,.map x,out => .ret (x::out) | _,_,.split x,out => .ret (x::out.1,out.2)
  | _,_,.select d,out => (match out.2 with | [] => .ret .empty | x::ys => .push (.select d out.1) (.selectL d x ys)) | _,_,.selectL d x ys,out => .push (.select d ys) (.selectR x out)
  | _,_,.selectR x l,out => .ret (.fork x l out) | _,_,.flatL x r,out => .push (.flatten r) (.flatR out x) | _,_,.flatR xs x,out => .go (.concat xs (x::out))
  | _,_,.inject x,out => .push (.inject x out) .replaced | _,_,.replaced,out => .go (.select out.length out) | _,_,.inserted,out => .ret (out,[])
  | _,_,.insertL y r,out => .ret (.fork y out.1 r,true::out.2) | _,_,.insertR y l,out => .ret (.fork y l out.1,false::out.2) | _,_,.retire r,_out => .go (.retire r [])
  | _,_,.sorted w xs,out => .push (.map out) (.keys w xs) | _,_,.keys w xs,out => .push (.select xs.length out) (.spatial w xs)
  | _,_,.spatial w xs,out => .push (.tabulate w xs) (.dictionary out) | _,_,.dictionary t,out => .ret (t,out)
  | _,_,.insertedAt w t s i,out => .push (.retire t out.2) (.retired w s i out.1 out.2) | _,_,.retired w s i t path,_out => .push (.assign s (some i) w.w i.key) (.assigned t path)
  | _,_,.assigned t path,out => .ret (t,path,out) | _,_,.routed w h p i,out => .push (.reframe w out.2.1 out.1 h (h.length+1) p) (.ready w out.1 out.2.2 [i] out.2.1)
  | _,_,.located w h c,out => (match out with | none => .ret ⟨h,⟨c,0⟩⟩ | some i => .push (.assign c.slots none w.w i.key) (.removed w c.tree h c.stack i))
  | _,_,.removed w t h p i,out => .push (.pop w t i h (h.length+1) p) (.ready w t out [] [])
  | _,_,.ready w t s xs _path,out => let d := out.value.heap; .push (.carry w t out.mem 0 xs (out.mem.length+1) out.value.out) (.final t s d)
  | _,_,.final t s d,out => .ret ⟨out.mem,⟨⟨t,out.value.out,s⟩,d+out.value.heap⟩⟩ | _,_,.setup w xs,out => .push (.construct w none out.1 [] xs (.empty _)) (.opened out.1 out.2 (w.w+1))
  | _,_,.opened t s rank,out => let m := Phys.save out.mem rank out.value.out .nil; .ret ⟨m.mem,⟨⟨t,m.value,s⟩,1+out.value.heap⟩⟩ | _,_,.reset w,out => .go (.build w out)
  | _,_,.refresh t s,out => .ret ⟨out.mem,⟨⟨t,out.value.out,s⟩,out.value.heap⟩⟩ | _,_,.width,out => .ret (out+1) | _,_,.report,out => .ret out.count
  | _,_,.started w xs,out => .push (.build (parameters w out) xs) .start | _,_,.staged w s e,out => let u := parameters w out; .push (.stage u s.mem s.ctl e) (.settle u s.age s.seed s.delta)
  | _,_,.start,out => finishWith out 0 out.value.heap 0 0 out.value.out false
  | _,_,.settle w age seed delta,out => let a := age+1; let d := delta+out.value.heap; if a < w.n then if d < capacity w then finishWith out a seed d 0 out.value.out false else .push (.refresh out.mem out.value.out) (.install a out.mem.length out.value.out false) else .push (.reset w out.mem out.value.out) (.install 0 out.mem.length out.value.out true)
  | _,_,.install age dropped mid retired,out => finishWith out age out.value.heap 0 dropped mid retired
  | _,_,.finish h c age seed delta dropped mid retired,out => .ret ⟨⟨h,c,age,seed,delta,out⟩,dropped,mid,retired⟩
def controller (τ : Domain) : Code τ := ⟨dispatch,resume⟩
end Handbook

/-- The machine uses precisely the two transition tables. -/
def program (τ : Domain) : Code τ := Handbook.controller τ

/-- Inputs of one public operation. The capacity is fixed separately.
There is no trace, budget, future edit or execution certificate here. -/

inductive Action (τ : Domain) where
  | start (xs : Jobs τ)
  | edit (s : State τ) (e : Edit τ.T)

def Action.req (w : Params) : Action τ → Req τ .finished
  | .start xs => .init w xs
  | .edit s e => .edit w s e

def Action.prior : Action τ → Nat
  | .start _ => 0
  | .edit s _ => Phys.host s.ctl

def Action.old : Action τ → Nat
  | .start _ => 0
  | .edit s _ => s.mem.length

def Action.input : Action τ → Nat
  | .start xs => xs.length
  | .edit _ _ => 1

/-- A finite loop bound, independent of history length. -/

def clock (n : Nat) := 256*Width.span n

def footprint (v : Done τ) := v.state.mem.length + v.dropped

def retired (v : Done τ) := if v.retireHost then Phys.host v.middle else 0

def emptyState (τ : Domain) : State τ := ⟨[],⟨.empty,.nil,.nil⟩,0,0,0,0⟩

def query (s : State τ) := execute (program τ) 2 (.query s)

def limit := 4096*K

namespace Storage

/- The two physical arrays. The first, once frozen, is read-only. A
worker can append only to live. The unique switch is at settlement. -/

structure Banks (τ : Domain) where
  cold : Heap τ
  live : Heap τ

def Banks.count (b : Banks τ) := b.cold.length + b.live.length

def Sees (b : Banks τ) (h : Heap τ) := h <+: b.live ∨ h <+: b.cold

def hot : Port → Bool
  | .first => false
  | .border => false
  | .rope => true
  | .panel => true
  | .source => true
  | .tag => false
  | .key => false
  | .maybe => false
  | .flag => false
  | .value => false
  | .choice => false
  | .batch => false
  | .median => false
  | .table => true
  | .jobs => false
  | .halves => false
  | .region => true
  | .revision => true
  | .stack => true
  | .item => false
  | .slots => false
  | .tokens => false
  | .split => false
  | .tree => false
  | .path => false
  | .moved => false
  | .routed => false
  | .setup => false
  | .operation => true
  | .depth => false
  | .finished => true
  | .number => false

/-- A head transition changes the array in only three ways. -/

inductive Shift (b : Banks τ) : Port → Banks τ → Prop where
  | stay (a : Port) : Shift b a b
  | write {a : Port} {l : _} : hot a = true → b.live <+: l → l.length ≤ b.live.length+5 →
      Shift b a ⟨b.cold,l⟩
  | freeze : b.cold = [] → Shift b .finished ⟨b.live,[]⟩

/-- Every captured array is either the unique mutable view, or a
read-only prefix of a bank that remains present. -/

def reqOK (σ : Banks τ) : {a : Port} → Req τ a → Prop
  | _,.first h _ _ _ => Sees σ h
  | _,.border h _ _ _ => Sees σ h
  | _,.meld h _ _ _ _ => h = σ.live
  | _,.clip h _ _ _ _ => h = σ.live
  | _,.merge h _ _ _ => h = σ.live
  | _,.dye h _ _ _ => h = σ.live
  | _,.spread h _ _ _ _ => h = σ.live
  | _,.mask h _ _ _ => h = σ.live
  | _,.fuse h _ _ _ => h = σ.live
  | _,.slice h _ _ _ => h = σ.live
  | _,.assemble h _ _ => h = σ.live
  | _,.point h _ _ _ => Sees σ h
  | _,.inverse h _ _ _ _ _ => Sees σ h
  | _,.suffix h _ _ _ _ => Sees σ h
  | _,.prefixPart h _ _ _ _ => Sees σ h
  | _,.span h _ _ _ _ => Sees σ h
  | _,.locate h _ _ _ => Sees σ h
  | _,.earlier h _ _ _ _ => Sees σ h
  | _,.tall h _ _ => Sees σ h
  | _,.observe h _ _ _ => Sees σ h
  | _,.seek h _ _ _ => Sees σ h
  | _,.ask h _ _ _ _ _ => Sees σ h
  | _,.probe h _ _ _ _ => Sees σ h
  | _,.both h _ _ _ _ _ => Sees σ h
  | _,.joinTest h _ _ _ _ => Sees σ h
  | _,.changeTest h _ _ _ _ _ _ => Sees σ h
  | _,.emit h _ _ _ _ _ => Sees σ h
  | _,.send h _ _ _ _ => Sees σ h
  | _,.compile h _ _ _ => h = σ.live
  | _,.repair h _ _ _ _ _ => h = σ.live
  | _,.copy g h _ _ => Sees σ g ∧ h = σ.live
  | _,.enumerate h _ _ => Sees σ h
  | _,.construct _ _ _ h _ _ => h = σ.live
  | _,.rejoin _ _ _ h _ _ _ _ _ _ => h = σ.live
  | _,.revise _ _ _ _ h _ _ => h = σ.live
  | _,.move _ _ _ _ h _ _ => h = σ.live
  | _,.sweep g _ h _ _ => Sees σ g ∧ h = σ.live
  | _,.owns h _ _ _ => Sees σ h
  | _,.collect h _ _ => Sees σ h
  | _,.reframe _ _ _ h _ _ => h = σ.live
  | _,.evacuate _ g h _ _ => Sees σ g ∧ h = σ.live
  | _,.pop _ _ _ h _ _ => h = σ.live
  | _,.push _ _ h _ _ _ => h = σ.live
  | _,.carry _ _ h _ _ _ _ => h = σ.live
  | _,.stage _ h _ _ => h = σ.live
  | _,.build _ _ => σ.live = []
  | _,.reset _ g _ => Sees σ g ∧ σ.live = []
  | _,.refresh g _ => Sees σ g ∧ σ.live = []
  | _,.read h _ => Sees σ h
  | _,.init _ _ => σ.live = [] ∧ σ.cold = []
  | _,.edit _ s _ => s.mem = σ.live ∧ σ.cold = []
  | _,.query s => Sees σ s.mem
  | _,_ => True

def frameOK (σ : Banks τ) : {a d : Port} → Frame τ a d → Prop
  | _,_,.seam h _ _ _ => h = σ.live
  | _,_,.cross h _ _ _ => h = σ.live
  | _,_,.fill h _ _ _ => h = σ.live
  | _,_,.sampleMask h _ _ _ => h = σ.live
  | _,_,.selected h _ _ _ _ _ => h = σ.live
  | _,_,.suffix h _ _ _ => Sees σ h
  | _,_,.firstHit h _ _ => Sees σ h
  | _,_,.atPoint h _ _ => Sees σ h
  | _,_,.threshold h _ _ _ => Sees σ h
  | _,_,.probeFirst h _ _ _ _ => Sees σ h
  | _,_,.probeSecond h _ _ _ _ _ => Sees σ h
  | _,_,.probeHit h _ _ _ => Sees σ h
  | _,_,.probeL h _ _ _ => Sees σ h
  | _,_,.probeR h _ _ _ _ => Sees σ h
  | _,_,.both h _ _ => Sees σ h
  | _,_,.joinL h _ _ _ _ => Sees σ h
  | _,_,.joinR h _ _ _ _ _ => Sees σ h
  | _,_,.joinX h _ _ _ _ _ _ => Sees σ h
  | _,_,.joinY h _ _ _ _ _ _ _ => Sees σ h
  | _,_,.joinHit h _ _ _ _ _ => Sees σ h
  | _,_,.changeL h _ _ _ _ _ _ => Sees σ h
  | _,_,.changeR h _ _ _ _ _ _ _ => Sees σ h
  | _,_,.choice h _ _ _ _ _ => Sees σ h
  | _,_,.emitR h _ _ _ _ => Sees σ h
  | _,_,.sendR h _ _ _ => Sees σ h
  | _,_,.planned h _ _ _ => h = σ.live
  | _,_,.compile h _ _ => h = σ.live
  | _,_,.listedL h _ _ => Sees σ h
  | _,_,.divide _ _ _ _ _ h _ => h = σ.live
  | _,_,.height _ _ _ h _ _ _ _ => h = σ.live
  | _,_,.newHeight _ _ _ h _ _ _ _ _ _ => h = σ.live
  | _,_,.editL h _ _ _ _ _ _ => Sees σ h
  | _,_,.editPoint _ _ _ h _ _ _ _ _ => h = σ.live
  | _,_,.rebuild _ _ _ h _ => h = σ.live
  | _,_,.sweepL g _ _ _ _ _ _ => Sees σ g
  | _,_,.sweepR g _ _ _ _ _ => Sees σ g
  | _,_,.collected h _ _ => Sees σ h
  | _,_,.evacuated g _ _ _ => Sees σ g
  | _,_,.found _ _ _ h _ _ _ _ => h = σ.live
  | _,_,.carryJobs _ _ h _ _ _ _ => h = σ.live
  | _,_,.carryNext _ _ h _ _ _ => h = σ.live
  | _,_,.routed _ h _ _ => h = σ.live
  | _,_,.located _ h _ => h = σ.live
  | _,_,.removed _ _ h _ _ => h = σ.live
  | _,_,.setup _ _ => σ.live = []
  | _,_,.reset _ => σ.live = []
  | _,_,.started _ _ => σ.live = [] ∧ σ.cold = []
  | _,_,.staged _ s _ => s.mem = σ.live ∧ σ.cold = []
  | _,_,.start => σ.cold = []
  | _,_,.settle _ _ _ _ => σ.cold = []
  | _,_,.install _ dropped _ _ => dropped = σ.cold.length
  | _,_,.finish h _ _ _ _ dropped _ _ => h = σ.live ∧ dropped = σ.cold.length
  | _,_,_ => True

def valueOK (σ : Banks τ) : (a : Port) → Payload τ a → Prop
  | .rope,v => v.mem = σ.live
  | .panel,v => v.mem = σ.live
  | .source,v => v.mem = σ.live
  | .table,v => v.mem = σ.live
  | .region,v => v.mem = σ.live
  | .revision,v => v.mem = σ.live
  | .stack,v => v.mem = σ.live
  | .operation,v => v.mem = σ.live
  | .finished,v => v.state.mem = σ.live ∧ v.dropped = σ.cold.length
  | _,_ => True

def instrOK (b : Banks τ) : Instr τ a → Prop
  | .go q => reqOK b q
  | .ret v => valueOK b _ v
  | .push q k => reqOK b q ∧ frameOK b k

def stackOK (b : Banks τ) : {a : Port} → Stack τ .finished a → Prop
  | _,.empty => True
  | _,.more k s => frameOK b k ∧ stackOK b s

def valid (b : Banks τ) : Config τ .finished → Prop
  | .live x s => instrOK b x ∧ stackOK b s
  | .halt v => valueOK b .finished v

/-- Consecutive configurations, recording the allocation cursor and
the number of new records in every transition. The frozen bank remains
charged in full until delivery. -/

inductive Pathway : Banks τ → Config τ .finished → Banks τ → Config τ .finished →
    Nat → Nat → Nat → Prop where
  | one {b c : Banks τ} {a : Port} (i : Instr τ a) (s : Stack τ .finished a)
      (before : valid b (.live i s)) (mv : Shift b .finished c)
      (after : valid c (next (program τ) (.live i s))) :
      Pathway b (.live i s) c (next (program τ) (.live i s))
        1 (scratch (.live i s)) (c.count-b.count)
  | append {b c e : Banks τ} {x y z : Config τ .finished} {n h d m g f : Nat} :
      Pathway b x c y n h d → Pathway c y e z m g f →
      Pathway b x e z (n+m) (max h g) (d+f)

/-- Index into the actual driver, from zero at its entry point. -/

def after (x : Config τ .finished) : Nat → Config τ .finished
  | 0 => x
  | i+1 => next (program τ) (after x i)

def prior : Action τ → Banks τ
  | .start _ => ⟨[],[]⟩
  | .edit s _ => ⟨[],s.mem⟩

def entry (w : Params) (a : Action τ) : Config τ .finished :=
  .live (.go (a.req w)) .empty

end Storage

open Storage (entry after Banks)

namespace Host

/-- Four allocation sites. In particular assigning an existing
leaf, even to none, reserves no new cell. -/

def hole : Slots τ → Nat
  | .nil => 1
  | _ => 0

def tip : Tree τ → Nat
  | .empty => 1
  | _ => 0

def present : Tree τ → Nat
  | .empty => 0
  | .node .. => 1

def newEntry : {a : Port} → Req τ a → Nat
  | _,.assign s _ _ _ => hole s
  | _,.insert _ t => tip t
  | _,_ => 0

def clearEntry : {a : Port} → Req τ a → Nat
  | _,.retire t _ => present t
  | _,_ => 0

def newReturn : {a d : Port} → Frame τ a d → Nat
  | _,_,.selectR _ _ => 1
  | _,_,.insertL _ _ => 1
  | _,_,.insertR _ _ => 1
  | _,_,_ => 0

def fresh : Config τ .finished → Nat
  | .live (.go q) _ => newEntry q
  | .live (.ret _) (.more k _) => newReturn k
  | _ => 0

def release : Config τ .finished → Nat
  | .live (.go q) _ => clearEntry q
  | _ => 0

def made (x : Config τ .finished) : Nat → Nat
  | 0 => 0
  | j+1 => made x j + fresh (after x j)

def cleared (x : Config τ .finished) : Nat → Nat
  | 0 => 0
  | j+1 => cleared x j + release (after x j)

end Host

namespace Scratch

/- An immutable input has one additional lease over setup, and a
second over sorting. The observer even allows a full copy in both
places. Discharge these leases by the tabulation walk. The program
itself just transfers a reference. -/

def extra : {a : Port} → Req τ a → Nat
  | _,.setup _ xs => xs.length
  | _,.build _ xs => xs.length
  | _,_ => 0

def leases : Config τ .finished → Nat
  | .live (.go q) _ => extra q
  | _ => 0

/-- Explicit pool rule. Reserve four fresh scratch records at entry
to a transition, for the new head, a possible continuation and up
to two new list or plan nodes. Even aliases can receive a separate
buffer. Transfer the surviving records and release all others,
including unused reserves. -/

def reserve (x : Config τ .finished) := 4+leases x

def free (x : Config τ .finished) :=
  scratch x + reserve x - scratch (next (program τ) x)

def acquired (x : Config τ .finished) : Nat → Nat
  | 0 => scratch x
  | n+1 => acquired x n + reserve (after x n)

def released (x : Config τ .finished) : Nat → Nat
  | 0 => 0
  | n+1 => released x n + free (after x n)

end Scratch

namespace Device

abbrev CodeState (τ : Domain) := Config τ .finished

/-- Execution without resource observations. No clock test except
the loop bound, which will be proved sufficient before each call. -/

def pilot : Nat → CodeState τ → CodeState τ
  | 0,x => x
  | _+1,.halt v => .halt v
  | n+1,.live i s => pilot n (next (program τ) (.live i s))

def execute (w : Params) (a : Action τ) := pilot (clock w.n) (entry w a)

/-- The observer is not read by any dispatcher. Its saved field is
maintained by push and pop, without scanning the stack. -/

structure Meter where
  steps : Nat
  saved : Nat
  high : Nat
  made : Nat
  cleared : Nat
  acquired : Nat
  released : Nat

def held : CodeState τ → Nat
  | .live _ s => s.space
  | .halt _ => 0

def advanceHeld (x : CodeState τ) (n : Nat) :=
  match x with
  | .live (.push _ k) _ => k.charge+n
  | .live (.ret _) (.more k _) => n-k.charge
  | _ => n

def active (x : CodeState τ) (n : Nat) :=
  match x with
  | .live i _ => i.space + n
  | .halt _ => 0

def logStep (x y : CodeState τ) (m : Meter) : Meter :=
  let now := active x m.saved
  let extra := Scratch.reserve x
  let g := advanceHeld x m.saved
  ⟨m.steps+1,g,max m.high now,m.made + Host.fresh x,m.cleared + Host.release x,
    m.acquired + extra,m.released + (now + extra - active y g)⟩

def profile : Nat → CodeState τ → Meter → CodeState τ × Meter
  | 0,x,m => (x,m)
  | _+1,.halt v,m => (.halt v,m)
  | n+1,.live i s,m =>
    let x := Config.live i s
    let y := next (program τ) x
    profile n y (logStep x y m)

def boot (x : CodeState τ) : Meter := ⟨0,0,0,0,0,active x 0,0⟩

def inspect (w : Params) (a : Action τ) :=
  profile (clock w.n) (entry w a) (boot (entry w a))

def expected (x : CodeState τ) (i h : Nat) : Meter :=
  ⟨i,held (after x i),h,Host.made x i,Host.cleared x i,Scratch.acquired x i,Scratch.released x i⟩

/-- Resource observations. The four counters after the constant-cost
read include every host allocation, retirement and scratch transfer. -/

def score (a : Action τ) (v : Done τ) (m : Meter) : Result (State τ) :=
  let high := footprint v
  let writes := high-a.old
  ⟨v.state,v.state.cached, m.steps + writes + v.dropped + retired v + 2 +
     m.made + m.cleared + m.acquired + m.released,
    4096*(32 + a.input + high + m.high + a.prior + m.made)⟩

def run (w : Params) (a : Action τ) : Result (State τ) :=
  let p := inspect w a
  match p.1 with
  | .halt v => score a v p.2
  | .live .. => ⟨emptyState τ,0,p.2.steps,p.2.high⟩

def start (w : Params) (xs : Jobs τ) := run w (.start xs)

def edit (w : Params) (s : State τ) (e : Edit τ.T) := run w (.edit s e)

/-- Includes within-instruction coexistence of old, returned and new
records, five possible appends and sixteen blocks of local registers. -/

def fits (w : Params) (a : Action τ) (i : Nat) : Prop :=
  let x := entry w a
  let y := after x i
  ∃ q, Storage.valid q y ∧ a.old ≤ q.count ∧
    4096*(q.count + 5 + a.prior + Host.made x (i+1) +
      scratch y + Scratch.reserve y + a.input + 16) ≤ (run w a).peak

/-- A statement exclusively about this implementation. The two banks
in the conclusion include every dead cell up to the end of the call. -/

structure Ledger (w : Params) (a : Action τ) (v : Done τ) (c : Banks τ)
    (t h d : Nat) : Prop where
  path : Storage.Pathway (Storage.prior a) (entry w a) c (.halt v) t h d
  clockBound : t ≤ clock w.n
  driver : execute w a = .halt v
  meter : inspect w a = (.halt v,expected (entry w a) t h)
  state : (run w a).state = v.state
  answer : (run w a).answer = v.state.cached
  live : c.live = v.state.mem
  released : c.cold.length = v.dropped
  writes : a.old + d = v.state.mem.length + v.dropped
  writeBound : d ≤ 5*t
  hosts : a.prior + Host.made (entry w a) t = Phys.host v.state.ctl +
    retired v + Host.cleared (entry w a) t
  leases : Scratch.acquired (entry w a) t = Scratch.released (entry w a) t
  work : (run w a).work = t + d + v.dropped + retired v + 2 +
    Host.made (entry w a) t + Host.cleared (entry w a) t +
    Scratch.acquired (entry w a) t + Scratch.released (entry w a) t
  peak : (run w a).peak = 4096*(32 + a.input + c.count + h + a.prior + Host.made (entry w a) t)
  during : ∀ i, i < t → fits w a i

def limit := 32*Engine.limit

end Device

namespace Registers

def ceiling (n : Nat) := 32*(4096*Width.span n)

open Device (profile boot Meter)

def observedAt (w : Params) (a : Action τ) (i : Nat) :=
  profile i (entry w a) (boot (entry w a))

structure MeterFit (n : Nat) (m : Meter) : Prop where
  steps : m.steps ≤ n
  saved : m.saved ≤ n
  peak : m.high ≤ n
  made : m.made ≤ n
  cleared : m.cleared ≤ n
  leases : m.acquired ≤ n
  free : m.released ≤ n

/-- A uniform scalar layout for the comparison RAM. The largest
persistent scalar bound is cap. The transient count in an assembly
record may be twice cap. Word addresses include the block offset. -/

def bits (n : Nat) := 117 + 4*(n.log2+1)

def span (n : Nat) := 1048576 * ceiling n

end Registers

namespace Layout

/-- Eight disjoint address ranges. The two array banks can exchange
roles without any move. The others are for the host, scratch, input,
the handle stack, the output and local registers. A reserved address
does not have to be initialized before its first use. -/

def blocks (n : Nat) := 32*K*n

def words (n : Nat) := 8*Device.limit*n

structure Location (n : Nat) where
  range : Fin 8
  index : Fin (blocks n)
  offset : Fin 4096

def address {n : Nat} (p : Location n) :=
  4096*(p.range.val*blocks n + p.index.val) + p.offset.val

/-- Individual physical pools. A freed host record need not be reused
before the end of the call. Scratch uses its free list throughout. -/

structure During (w : Params) (a : Action τ) (i : Nat) : Prop where
  arrays : ∃ q, Storage.valid q (after (entry w a) i) ∧
    q.live.length + 5 ≤ blocks w.n ∧ q.cold.length ≤ blocks w.n
  scratch : let y := after (entry w a) i
    Engine.scratch y + Scratch.reserve y ≤ blocks w.n
  host : a.prior + Host.made (entry w a) (i+1) ≤ blocks w.n

structure Pools (w : Params) (a : Action τ) (v : Done τ) (c : Banks τ) (t : Nat) : Prop where
  localRoom : 32 ≤ blocks w.n
  incoming : a.input ≤ blocks w.n
  bumped : a.old ≤ c.count ∧ c.count + 5 ≤ blocks w.n
  both : v.state.mem.length + v.dropped + 5 ≤ blocks w.n
  host : a.prior + Host.made (entry w a) t ≤ blocks w.n
  terminal : Phys.host v.state.ctl + retired v ≤ blocks w.n
  cleared : Scratch.acquired (entry w a) t = Scratch.released (entry w a) t
  every : ∀ i, i < t → During w a i

/-- Non-executing observer of the profile. Count every reservation,
including scratch, and the releases made before returning. -/

structure Tally where
  steps : Nat
  acquired : Nat
  released : Nat

def Tally.add (a b : Tally) : Tally :=
  ⟨a.steps+b.steps,a.acquired+b.acquired,a.released+b.released⟩

def tally (w : Params) (a : Action τ) : Tally :=
  match Device.inspect w a with
  | (.live ..,_) => ⟨0,0,0⟩
  | (.halt v,m) => ⟨m.steps,footprint v-a.old + m.made + m.acquired,
      v.dropped + retired v + m.cleared + m.released⟩

/-- All addresses can be reserved once. Initializing unused addresses
is unnecessary. The separate observation of occupied space uses the
actual peak across all instructions and all operation boundaries. -/

structure Fixed (n : Nat) : Prop where
  size : words n = 8*Device.limit*n
  capacity : words n < 2^Registers.bits n
  valid : ∀ p : Location n, address p < words n
  injective : ∀ p q : Location n, address p = address q → p = q
  handles : n ≤ blocks n

end Layout

namespace Online

/-- Pool representation. Only two words are needed at the root.
There is no scan or initialization of unused positions. -/

structure PoolState where
  top : Nat
  free : List Nat

def issue (p : PoolState) : Nat × PoolState :=
  match p.free with
  | [] => (p.top,⟨p.top+1,[]⟩)
  | k::ks => (k,⟨p.top,ks⟩)

def release (p : PoolState) (i : Nat) : PoolState := ⟨p.top,i::p.free⟩

structure PoolOk (n : Nat) (p : PoolState) (live : List Nat) : Prop where
  high : p.top ≤ n
  cover : (p.free ++ live).Perm (List.range p.top)

/-- Public endpoint pair. The caller never supplies a key for a new job. -/

structure Span (τ : Domain) where
  l : τ.T
  r : τ.T
  positive : l < r

def Span.job (x : Span τ) (k : Nat) : J τ := ⟨k,x.l,x.r,x.positive⟩

def endpoints (i : J τ) : Span τ := ⟨i.l,i.r,i.pos⟩

/-- Opening uses one descent and one return per initializer and one
empty-list case. The high count includes the suspended activations. -/

structure Labeled (τ : Domain) where
  jobs : Jobs τ
  steps : Nat
  high : Nat

def loadJobs (first : Nat) : List (Span τ) → Labeled τ
  | [] => ⟨[],1,1⟩
  | x::xs =>
    let u := loadJobs (first+1) xs
    ⟨x.job first::u.jobs,u.steps+2,u.high+1⟩

def initial (data : List (Span τ)) := (loadJobs 0 data).jobs

def initPool (data : List (Span τ)) : PoolState := ⟨data.length,[]⟩

def Registry (n : Nat) (p : PoolState) (xs : Jobs τ) := PoolOk n p (xs.map Job.key)

inductive Request (τ : Domain) where
  | insert (x : Span τ)
  | erase (key : Nat)

/-- External requirements use the currently live jobs. A handle may
be reused after deletion. -/

def Allowed (n : Nat) (xs : Jobs τ) : Request τ → Prop
  | .insert _ => xs.length < n
  | .erase i => i ∈ xs.map Job.key

structure Ticket (τ : Domain) where
  edit : Edit τ.T
  handle : Option Nat
  pool : PoolState

def ticket (p : PoolState) : Request τ → Ticket τ
  | .insert x =>
    let z := issue p
    ⟨.put (x.job z.1),some z.1,z.2⟩
  | .erase i => ⟨.del i,none,release p i⟩

def Response (n : Nat) (xs : Jobs τ) : Request τ → Option Nat → Prop
  | .insert _,some i => i < n ∧ i ∉ xs.map Job.key
  | .erase i,none => i ∈ xs.map Job.key
  | _,_ => False

/-- Independent update of the reference multiset from the public
request and returned handle. Response excludes malformed replies. -/

def update (xs : Jobs τ) : Request τ → Option Nat → Jobs τ
  | .insert x,some i => x.job i :: xs
  | .erase i,none => xs.filter (fun j => j.key != i)
  | _,_ => xs

/-- Future deletes name handles returned by this deterministic
allocation policy. The only legality tests are capacity and liveness. -/

def Admissible (n : Nat) (xs : Jobs τ) (p : PoolState) : List (Request τ) → Prop
  | [] => True
  | e::es =>
    let z := ticket p e
    Allowed n xs e ∧ Admissible n (update xs e z.handle) z.pool es

/-- Ephemeral, online public state. No job list, remaining sequence
or ledger is an input to the next operation. -/

structure Server (τ : Domain) where
  pool : PoolState
  core : State τ

structure Reply (τ : Domain) where
  server : Server τ
  handle : Option Nat
  answer : Nat
  work : Nat
  peak : Nat

def read (s : Server τ) := Engine.query s.core

/-- Include the label pass, a call and return, with all input jobs
and the label stack counted even during execution of the core. -/

def start (w : Params) (data : List (Span τ)) : Reply τ :=
  let z := loadJobs 0 data
  let r := Device.start w z.jobs
  ⟨⟨initPool data,r.state⟩,none,r.answer,z.steps+2+r.work,
    4096*(8+data.length+z.high+z.jobs.length)+r.peak⟩

def transfer : PoolState → Request τ → Nat
  | ⟨_,[]⟩,.insert _ => 0
  | _,_ => 1

/-- One dispatch, at most one list allocation or release, one return.
The free list and both the before and after records are charged.
The remaining operations are on the measured instruction worker. -/

def edit (w : Params) (s : Server τ) (e : Request τ) : Reply τ :=
  let z := ticket s.pool e
  let r := Device.edit w s.core z.edit
  ⟨⟨z.pool,r.state⟩,z.handle,r.answer,2+transfer s.pool e+r.work,
    4096*(8+s.pool.free.length)+r.peak⟩

def disposal (s : Server τ) := Phys.outstanding s.core + s.pool.free.length

def usage (w : Params) (r : Reply τ) : List (Request τ) → Phys.Usage
  | [] => ⟨r.work,r.peak,disposal r.server⟩
  | e::es =>
    let u := usage w (edit w r.server e) es
    ⟨r.work+u.work,max r.peak u.peak,u.disposal⟩

structure Snapshot (n : Nat) (xs : Jobs τ) (q : Reply τ) : Prop where
  keys : Registry (τ:=τ) n q.server.pool xs
  optimum : MaximumPacking xs q.answer
  cached : read q.server = ⟨.halt q.answer,2,1⟩
  storage : q.peak ≤ Layout.words n

def Checks (w : Params) (xs : Jobs τ) (q : Reply τ) : List (Request τ) → Prop
  | [] => Snapshot w.n xs q
  | e::es =>
    let z := edit w q.server e
    Snapshot w.n xs q ∧ Allowed w.n xs e ∧ Response w.n xs e z.handle ∧
      Checks w (update xs e z.handle) z es

end Online

namespace Format

open Online (PoolState Request Reply ticket)

/-- Activity in the handle service outside the instruction loop. -/

structure Shell where
  steps : Nat
  space : Nat
  before : Nat
  pushed : Nat
  popped : Nat

def labeling (m : Nat) : Shell := ⟨2*m+3,9+3*m,0,0,0⟩

def update (p : PoolState) (e : Request τ) : Shell :=
  let k := p.free.length
  match e with
  | .erase _ => ⟨2,8+k,k,1,0⟩
  | .insert _ => ⟨2,8+k,k,0,Online.transfer p e⟩

def tally (w : Params) (a : Engine.Action τ) (c : Shell) : Layout.Tally :=
  (Layout.tally w a).add ⟨c.steps+2,c.pushed,c.popped⟩

def stepAction (q : Reply τ) (e : Request τ) : Engine.Action τ :=
  .edit q.server.core (ticket q.server.pool e).edit

/-- Read-only accounting over consecutive public replies. -/

def totals (w : Params) (a : Engine.Action τ) (q : Reply τ)
    (c : Shell) : List (Request τ) → Layout.Tally
  | [] => tally w a c
  | e::es => (tally w a c).add (totals w (stepAction q e)
      (Online.edit w q.server e) (update q.server.pool e) es)

end Format

namespace Census

/- Every host cell is represented by the value seen at its root.
A child is a reference to a cell with that denotation. Repeated
denotations do not lead to a discount for the owning occurrences. -/

def spatial : Tree τ → List (Tree τ)
  | .empty => []
  | .node n x l r => .node n x l r :: (spatial l ++ spatial r)

def rows (roots : List (Tree τ)) := roots.flatMap spatial

/-- none reserves the trie parent during an assignment. -/

abbrev Row (τ : Domain) := Option (Slots τ)

def cells : Slots τ → List (Row τ)
  | .nil => []
  | .item v => [some (.item v)]
  | .fork l r => some (.fork l r) :: (cells l ++ cells r)

/-- The cursor uses a subtree of the following owner. A shared
root can be followed by its duplicate during evacuation. Barriers
separate the return from the outer stack. -/

inductive Role (τ : Domain) where
  | own (s : Slots τ)
  | parent (s : Slots τ)
  | cursor (s : Slots τ)
  | shared (s : Slots τ)
  | echo (s : Slots τ)
  | stop

def keep : Role τ → List (Row τ)
  | .own s | .shared s => cells s
  | .parent s => none :: cells s
  | _ => []

def pool (rs : List (Role τ)) := rs.flatMap keep

inductive Sound : List (Role τ) → Prop where
  | nil : Sound []
  | own {rs} (s) : Sound rs → Sound (.own s::rs)
  | parent {rs} (s) : Sound rs → Sound (.parent s::rs)
  | stop {rs} : Sound rs → Sound (.stop::rs)
  | cursor {s t rs} : cells s ⊆ cells t → Sound rs → Sound (.cursor s::.own t::rs)
  | shared {rs} (s) : Sound rs → Sound (.shared s::rs)
  | echo {rs} (s) : Sound rs → Sound (.shared s::.echo s::rs)

/-- Trees are immutable during a call. Slot parents can be rewritten. -/

structure View (τ : Domain) where
  forest : List (Tree τ)
  roles : List (Role τ)

def blank (τ : Domain) : View τ := ⟨[],[]⟩

def View.plus (x y : View τ) : View τ := ⟨x.forest++y.forest,x.roles++y.roles⟩

/-- The new spatial record, if any, points only to old subtrees. -/

def linked (ts : List (Tree τ)) : Tree τ → Prop
  | .empty => False
  | .node _ _ l r => spatial l ++ spatial r ⊆ ts

/-- A slot transition has a common part with unchanged denotations,
and at most one new or rewritten head. We count a reservation for
the parent as a head until the corresponding child returns. -/

def Rewrite (xs ys : List (Row τ)) (k : Nat) :=
  ∃ rest old fresh, xs.Perm (old ++ rest) ∧ ys.Perm (fresh ++ rest) ∧
    fresh.length + k ≤ 1

def middle (retired : Bool) (s : Slots τ) : Role τ :=
  if retired then .own s else .echo s

/-- Classify all host pointers of the controller, including borrowed roots. -/

def request : {a : Port} → Req τ a → View τ
  | _,.construct _ _ t _ _ _ => ⟨[t],[]⟩
  | _,.revise _ _ _ t _ _ _ => ⟨[t],[]⟩
  | _,.move _ _ _ t _ _ _ => ⟨[t],[]⟩
  | _,.sweep _ t _ _ _ => ⟨[t],[]⟩
  | _,.owns _ _ t _ => ⟨[t],[]⟩
  | _,.reframe _ _ t _ _ _ => ⟨[t],[]⟩
  | _,.evacuate t _ _ _ _ => ⟨[t],[]⟩
  | _,.pop _ t _ _ _ _ => ⟨[t],[]⟩
  | _,.push _ t _ _ _ _ => ⟨[t],[]⟩
  | _,.carry _ t _ _ _ _ _ => ⟨[t],[]⟩
  | _,.lookup s _ _ => ⟨[],[.cursor s]⟩
  | _,.assign s _ _ _ => ⟨[],[.own s]⟩
  | _,.flatten t => ⟨[t],[]⟩
  | _,.replace t _ => ⟨[t],[]⟩
  | _,.insert _ t => ⟨[t],[]⟩
  | _,.retire t _ => ⟨[t],[]⟩
  | _,.route _ t s _ => ⟨[t],[.own s]⟩
  | _,.stage _ _ s _ => ⟨[s.tree],[.own s.slots]⟩
  | _,.reset _ _ u => ⟨[u.tree],[.cursor u.slots]⟩
  | _,.refresh _ u => ⟨[u.tree],[.shared u.slots]⟩
  | _,.edit _ s _ => ⟨[s.ctl.tree],[.own s.ctl.slots]⟩
  | _,.query s => ⟨[s.ctl.tree],[.own s.ctl.slots]⟩
  | _,_ => blank τ

def frame : {a d : Port} → Frame τ a d → View τ
  | _,_,.divide _ _ _ l r _ _ => ⟨[l,r],[]⟩
  | _,_,.madeL _ _ _ r _ _ _ => ⟨[r],[]⟩
  | _,_,.rebuild _ _ t _ _ => ⟨[t],[]⟩
  | _,_,.sweepL _ _ r _ _ _ _ => ⟨[r],[]⟩
  | _,_,.reframed _ _ t _ _ => ⟨[t],[]⟩
  | _,_,.evacuated _ t _ _ => ⟨[t],[]⟩
  | _,_,.found _ t _ _ _ _ _ _ => ⟨[t],[]⟩
  | _,_,.popped _ t _ _ _ => ⟨[t],[]⟩
  | _,_,.carryJobs _ t _ _ _ _ _ => ⟨[t],[]⟩
  | _,_,.carryNext _ t _ _ _ _ => ⟨[t],[]⟩
  | _,_,.assignL s => ⟨[],[.parent s]⟩
  | _,_,.assignR s => ⟨[],[.parent s]⟩
  | _,_,.selectR _ l => ⟨[l],[]⟩
  | _,_,.flatL _ r => ⟨[r],[]⟩
  | _,_,.insertL _ r => ⟨[r],[]⟩
  | _,_,.insertR _ l => ⟨[l],[]⟩
  | _,_,.retire r => ⟨[r],[]⟩
  | _,_,.dictionary t => ⟨[t],[]⟩
  | _,_,.insertedAt _ t s _ => ⟨[t],[.own s]⟩
  | _,_,.retired _ s _ t _ => ⟨[t],[.own s]⟩
  | _,_,.assigned t _ => ⟨[t],[]⟩
  | _,_,.located _ _ c => ⟨[c.tree],[.own c.slots]⟩
  | _,_,.removed _ t _ _ _ => ⟨[t],[]⟩
  | _,_,.ready _ t s _ _ => ⟨[t],[.own s]⟩
  | _,_,.final t s _ => ⟨[t],[.own s]⟩
  | _,_,.opened t s _ => ⟨[t],[.own s]⟩
  | _,_,.refresh t s => ⟨[t],[.shared s]⟩
  | _,_,.staged _ s _ => ⟨[s.ctl.tree],[.own s.ctl.slots]⟩
  | _,_,.start => ⟨[],[.stop]⟩
  | _,_,.settle _ _ _ _ => ⟨[],[.stop]⟩
  | _,_,.install _ _ mid retired => ⟨[mid.tree],[middle retired mid.slots]⟩
  | _,_,.finish _ c _ _ _ _ mid retired => ⟨[c.tree,mid.tree],[.shared c.slots,middle retired mid.slots]⟩
  | _,_,_ => blank τ

def result : (a : Port) → Payload τ a → View τ
  | .slots,v => ⟨[],[.own v]⟩
  | .tree,v => ⟨[v],[]⟩
  | .moved,v => ⟨[v.1],[]⟩
  | .routed,v => ⟨[v.1],[.own v.2.2]⟩
  | .setup,v => ⟨[v.1],[.own v.2]⟩
  | .operation,v => ⟨[v.value.out.tree],[.shared v.value.out.slots]⟩
  | .finished,v => ⟨[v.state.ctl.tree,v.middle.tree],[.shared v.state.ctl.slots,middle v.retireHost v.middle.slots]⟩
  | _,_ => blank τ

def head : Instr τ a → View τ
  | .ret v => result a v
  | .go q => request q
  | .push q k => (request q).plus (frame k)

def stack : {a : Port} → Stack τ d a → View τ
  | _,.empty => blank τ
  | _,.more k s => (frame k).plus (stack s)

def atStep : Config τ d → View τ
  | .live i s => (head i).plus (stack s)
  | .halt v => result d v

open Storage (valid Shift)

/-- An allocation order, newest first. Every child of every spatial
record is represented by an older record. -/

inductive Wired : List (Tree τ) → Prop
  | nil : Wired []
  | cons {t xs} : linked xs t → Wired xs → Wired (t::xs)

/-- This table is an observer. It does not add a dictionary operation
to the machine. Duplicate record occurrences are charged separately. -/

structure Backed (x : Config τ .finished) (m : Nat) (ts : List (Tree τ)) : Prop where
  ready : Sound (atStep x).roles
  order : Wired ts
  present : rows (atStep x).forest ⊆ ts
  fits : ts.length+(pool (atStep x).roles).length ≤ m

structure Extension (x : Config τ .finished) (ts us : List (Tree τ)) : Prop where
  edit : let p := atStep x
         let q := atStep (next (program τ) x)
         ∃ z, us = z ++ ts ∧ (∀ t ∈ z, linked (rows p.forest) t) ∧
           rows q.forest ⊆ z ++ rows p.forest ∧
           z.length+(pool q.roles).length ≤ (pool p.roles).length+Host.fresh x ∧
           Rewrite (pool p.roles) (pool q.roles) z.length

structure Trail (x : Config τ .finished) (m : Nat) (h : Nat → List (Tree τ)) : Prop where
  initial : h 0 = rows (atStep x).forest
  follows : ∀ i, Extension (after x i) (h i) (h (i+1))
  backed : ∀ i, Backed (after x i) (m+Host.made x i) (h i)

/-- Bank occupancy indexed by the same instruction number as the
host trail. The complete cold bank stays charged until delivery. -/

structure Series (b : Banks τ) (x : Config τ .finished) (c : Banks τ)
    (t : Nat) (bs : Nat → Banks τ) : Prop where
  first : bs 0 = b
  last : bs t = c
  coherent : ∀ i, i ≤ t → valid (bs i) (after x i)
  motion : ∀ i, i < t → Shift (bs i) .finished (bs (i+1))

end Census

end Interval.Live.Engine
