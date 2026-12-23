module

public import RangeLIS.Problem

@[expose] public section

/-!
Word instructions, deterministic control, storage, and the public cost model.
-/

/-! A structured word RAM. Two record arrays grow one record at a time.
A record has two fixed fields and bank b has an auxiliary row.
Address zero gives the pair of zeroes. A local variable is addressed
by a fixed stack offset. Inputs are consumed from
the front and outputs are recorded with the latest word first. -/

namespace RangeLIS.CPU

/-- The two arrays, each addressed by a one-based record number. -/
inductive Bank | a | b

/-- The five general-purpose word registers. -/
inductive Reg | r0 | r1 | r2 | r3 | r4
  deriving DecidableEq

/-- An array of immutable two-word records indexed up to size.
The value at zero and the unused suffix are always zero pairs. -/
structure Pool where
  size : Nat
  atAddr : Nat → Nat × Nat

/-- An unallocated array with frontier zero. -/
def Pool.empty : Pool := ⟨0,fun _ => (0,0)⟩

/-- Check the allocation frontier before a memory access. -/
def Pool.read (h : Pool) (i : Nat) : Nat × Nat :=
  if i ≤ h.size then h.atAddr i else (0,0)

/-- Append a pair at the next one-based address. -/
def Pool.push (h : Pool) (x y : Nat) : Pool :=
  ⟨h.size+1,fun i => if i = h.size+1 then (x,y) else h.atAddr i⟩

/-- An ordinary indexed array with a stack of overwritten words.
Each stack entry stores its row, column and previous word. -/
structure Pages where
  data : Nat → Nat → Nat
  log : List (Nat × Nat × Nat)

/-- The initially zero array with an empty undo log. -/
def Pages.empty : Pages := ⟨fun _ _ => 0,[]⟩

/-- Write one word and log its previous value and address. -/
def Pages.set (v : Pages) (p i z : Nat) : Pages :=
  ⟨fun q j => if p = q ∧ i = j then z else v.data q j,(p,i,v.data p i)::v.log⟩

/-- Undo the latest edit, leaving an empty log unchanged. -/
def Pages.pop (v : Pages) : Pages :=
  match v.log with
  | [] => v
  | (p,i,z)::xs => ⟨fun q j => if p = q ∧ i = j then z else v.data q j,xs⟩

/-- Perform as many single-edit pops as specified. -/
def Pages.undo : Nat → Pages → Pages
  | 0, v => v
  | j+1, v => undo j v.pop

/-- Each record in bank b also reserves a row of base initially zero
words. The row length is chosen on the empty bank. The register
rounds is available to the program. A pin selects the column for a
write. Addressing row p and column i uses (p−1) times base plus i. -/
structure Board extends Pool where
  base : Nat
  rounds : Nat
  pin : Nat
  pages : Pages

/-- The empty second bank before configuration. -/
def Board.empty : Board := ⟨.empty,0,0,0,.empty⟩

/-- Set a lower bound on row width and set the rounds register.
Configuration changes only while the bank has no records. -/
def Board.setup (h : Board) (b d : Nat) : Board :=
  if h.size = 0 then {h with base := max h.base b, rounds := d} else h

/-- Append a record, bringing one more zero row into use. -/
def Board.add (h : Board) (x y : Nat) : Board := {h with toPool := h.toPool.push x y}

/-- Read a row and column, returning zero outside the bank. -/
def Board.fetch (h : Board) (p i : Nat) : Nat :=
  if 0 < p ∧ p ≤ h.size ∧ i < h.base then h.pages.data p i else 0

/-- Update a valid cell with logging, then clear the pin.
An invalid address only clears the pin. -/
def Board.write (h : Board) (p i z : Nat) : Board :=
  let v := if 0 < p ∧ p ≤ h.size ∧ i < h.base then h.pages.set p i z else h.pages
  {h with pages := v, pin := 0}

/-- The data part of the machine. The head of the tape is the
next input word. The output list is in reverse emission order. -/
structure State where
  a : Pool
  b : Board
  reg : Reg → Nat
  tape : List Nat
  out : List Nat

/-- A cold start has empty arrays, zero registers and no output. -/
def start (tape : List Nat) : State := ⟨.empty,.empty,fun _ => 0,tape,[]⟩

/-- Select the fixed record fields of one bank. -/
def State.pool (s : State) : Bank → Pool
  | .a => s.a
  | .b => s.b.toPool

/-- Change just one of the five registers. -/
def State.set (s : State) (r : Reg) (x : Nat) : State :=
  {s with reg := fun j => if j = r then x else s.reg j}

/-- Single-operand operations on records, registers and output. -/
inductive Unary
  | left (bank : Bank)
  | right (bank : Bank)
  | put (r : Reg)
  | emit
  | base | rounds | pin

/-- Two-operand operations on words, records and auxiliary rows. -/
inductive Binary
  | alloc (bank : Bank)
  | configure | fetch | write
  | add | sub | mul | div | mod | max | min | lt | eq

/-- Return the updated state and one word. The operations base and
rounds read the settings of the second bank, ignoring the operand. -/
def unary (s : State) (x : Nat) : Unary → State × Nat
  | .left k => (s,((s.pool k).read x).1)
  | .right k => (s,((s.pool k).read x).2)
  | .put r => (s.set r x,x)
  | .emit => ({s with out := x::s.out},x)
  | .base => (s,s.b.base)
  | .rounds => (s,s.b.rounds)
  | .pin => ({s with b := {s.b with pin := x}},x)

/-- Subtraction truncates. Division by zero gives zero and the
remainder at zero is the dividend. Allocation returns a one-based
address. A write uses its first operand as row and the pin as column. -/
def binary (s : State) (x y : Nat) : Binary → State × Nat
  | .alloc .a => ({s with a := s.a.push x y},s.a.size+1)
  | .alloc .b => ({s with b := s.b.add x y},s.b.size+1)
  | .configure => ({s with b := s.b.setup x y},0)
  | .fetch => (s,s.b.fetch x y)
  | .write => ({s with b := s.b.write x s.b.pin y},x)
  | .add => (s,x+y)
  | .sub => (s,x-y)
  | .mul => (s,x*y)
  | .div => (s,x/y)
  | .mod => (s,x%y)
  | .max => (s,max x y)
  | .min => (s,min x y)
  | .lt => (s,if x < y then 1 else 0)
  | .eq => (s,if x = y then 1 else 0)

/-- Finite programs. A bind places one word on the local stack for
the second expression. In a scope, again runs the first expression
with the current stack. Only the second expression is entered directly. -/
inductive Expr
  | val (x : Nat)
  | slot (i : Nat)
  | width
  | take
  | get (r : Reg)
  | one (o : Unary) (p : Expr)
  | two (o : Binary) (p q : Expr)
  | bind (p q : Expr)
  | test (p q r : Expr)
  | scope (body p : Expr)
  | again

/-- Evaluation on w-bit words, charged one step for every executed
node. The indices after w are the current body, program, local stack,
initial state, result, final state and cost. Arithmetic, literals,
reads from the input and new addresses must fit. All other values
are copies of existing words, zero, or the word width itself. -/
inductive Runs (w : Nat) :
    Expr → Expr → List Nat → State → Nat → State → Nat → Prop
  | val : x < 2^w → Runs w f (.val x) l s x s 1
  | slot : Runs w f (.slot i) l s (l[i]?.getD 0) s 1
  | width : Runs w f .width l s w s 1
  | take : s.tape = x::xs → x < 2^w → Runs w f .take l s x {s with tape := xs} 1
  | get : Runs w f (.get r) l s (s.reg r) s 1
  | one : Runs w f p l s x t i → unary t x o = (u,y) →
      Runs w f (.one o p) l s y u (i+1)
  | two : Runs w f p l s x t i → Runs w f q l t y u j →
      binary u x y o = (v,z) → z < 2^w → Runs w f (.two o p q) l s z v (i+j+1)
  | bind : Runs w f p l s x t i → Runs w f q (x::l) t y u j →
      Runs w f (.bind p q) l s y u (i+j+1)
  | yes : Runs w f p l s x t i → x ≠ 0 → Runs w f q l t y u j →
      Runs w f (.test p q r) l s y u (i+j+1)
  | no : Runs w f p l s 0 t i → Runs w f r l t y u j →
      Runs w f (.test p q r) l s y u (i+j+1)
  | scope : Runs w g p l s x t i → Runs w f (.scope g p) l s x t (i+1)
  | again : Runs w f f l s x t i → Runs w f .again l s x t (i+1)

end RangeLIS.CPU

/-! An explicit control stack. Code fields in a frame are pointers
into the fixed program. The two stacks are indexed from their tops. -/

namespace RangeLIS.CPU

/-- Enter a code location with its recursion body, or return a word. -/
inductive Phase
  | enter (body code : Expr)
  | leave (value : Nat)

/-- One return address with a tag and up to three operands.
Each operand is an opcode, a code pointer or a word. -/
inductive Frame
  | apply (o : Unary)
  | next (o : Binary) (body q : Expr)
  | combine (o : Binary) (x : Nat)
  | save (body q : Expr)
  | drop
  | choose (body q r : Expr)
  | pass

/-- A program counter, two stacks in top-first order and the data state. -/
structure Snapshot where
  atPC : Phase
  stack : List Frame
  localWords : List Nat
  data : State

/-- Start with both stacks empty and the program as its initial body. -/
def boot (p : Expr) (s : State) : Snapshot := ⟨.enter p p,[],[],s⟩

/-- A return with empty stacks, carrying the result and the final state. -/
def final (x : Nat) (t : State) : Snapshot := ⟨.leave x,[],[],t⟩

/-- One constant-cost transition. No successor is defined after halt,
on a failed drop or take, or on a literal or binary overflow. -/
def step (w : Nat) : Snapshot → Option Snapshot
  | ⟨.enter f p,k,l,s⟩ =>
    match p with
    | .val x => if x < 2^w then some ⟨.leave x,k,l,s⟩ else none
    | .slot i => some ⟨.leave (l[i]?.getD 0),k,l,s⟩
    | .width => some ⟨.leave w,k,l,s⟩
    | .get r => some ⟨.leave (s.reg r),k,l,s⟩
    | .take =>
      match s.tape with
      | [] => none
      | x::xs => if x < 2^w then some ⟨.leave x,k,l,{s with tape := xs}⟩ else none
    | .one o a => some ⟨.enter f a,.apply o::k,l,s⟩
    | .two o a b => some ⟨.enter f a,.next o f b::k,l,s⟩
    | .bind a b => some ⟨.enter f a,.save f b::k,l,s⟩
    | .test a b c => some ⟨.enter f a,.choose f b c::k,l,s⟩
    | .scope g a => some ⟨.enter g a,.pass::k,l,s⟩
    | .again => some ⟨.enter f f,.pass::k,l,s⟩
  | ⟨.leave x,k,l,s⟩ =>
    match k with
    | [] => none
    | a::ks =>
      match a with
      | .apply o => some ⟨.leave (unary s x o).2,ks,l,(unary s x o).1⟩
      | .next o f q => some ⟨.enter f q,.combine o x::ks,l,s⟩
      | .combine o y =>
        let z := binary s y x o
        if z.2 < 2^w then some ⟨.leave z.2,ks,l,z.1⟩ else none
      | .save f q => some ⟨.enter f q,.drop::ks,x::l,s⟩
      | .drop =>
        match l with
        | [] => none
        | _::ls => some ⟨.leave x,ks,ls,s⟩
      | .choose f q r => some ⟨.enter f (if x = 0 then r else q),.pass::ks,l,s⟩
      | .pass => some ⟨.leave x,ks,l,s⟩

/-- Iterate exactly the specified number of transitions.
Failure or an earlier halt makes the result absent. -/
def advance (w : Nat) : Nat → Snapshot → Option Snapshot
  | 0, c => some c
  | i+1, c => (step w c).bind (advance w i)

/-- The program halts after exactly j transitions. -/
def Halts (w : Nat) (p : Expr) (s : State) (x : Nat) (t : State) (j : Nat) :=
  advance w j (boot p s) = some (final x t)

end RangeLIS.CPU

namespace RangeLIS.CPU

/-- A list of the code locations, used to specify which pointers
are valid. Repetition of the same instruction tree is allowed. -/
def text : Expr → List Expr
  | .one o p => .one o p :: text p
  | .two o p q => .two o p q :: (text p ++ text q)
  | .bind p q => .bind p q :: (text p ++ text q)
  | .scope g p => .scope g p :: (text g ++ text p)
  | .test p q r => .test p q r :: (text p ++ text q ++ text r)
  | a => [a]

/-- Every number in the list fits in an unsigned w-bit word. -/
def Fits (w : Nat) (xs : List Nat) := ∀ x ∈ xs, x < 2^w

/-- The frontier and the stored pair fields fit, and all
unallocated addresses contain zero pairs. -/
structure Pool.Valid (w : Nat) (h : Pool) : Prop where
  size : h.size < 2^w
  zero : h.atAddr 0 = (0,0)
  unused : ∀ i, h.size < i → h.atAddr i = (0,0)
  small : ∀ i, (h.atAddr i).1 < 2^w ∧ (h.atAddr i).2 < 2^w

/-- Every row entry and every word in the log fits the width. -/
structure Pages.Valid (w : Nat) (h : Pages) : Prop where
  words : ∀ p i, h.data p i < 2^w
  records : ∀ e ∈ h.log, e.1 < 2^w ∧ e.2.1 < 2^w ∧ e.2.2 < 2^w

/-- Every nonzero auxiliary word and every saved edit refers to the
finite rectangle of allocated rows and their zero-based columns. -/
structure Pages.Resident (v : Pages) (rows cols : Nat) : Prop where
  cell : ∀ p i, v.data p i ≠ 0 → 0 < p ∧ p ≤ rows ∧ i < cols
  edit : ∀ e ∈ v.log, 0 < e.1 ∧ e.1 ≤ rows ∧ e.2.1 < cols

/-- The records, settings and auxiliary storage are valid. -/
structure Board.Valid (w : Nat) (h : Board) : Prop where
  pool : h.toPool.Valid w
  base : h.base < 2^w
  rounds : h.rounds < 2^w
  pin : h.pin < 2^w
  pages : h.pages.Valid w
  resident : h.pages.Resident h.size h.base

/-- Both banks, all registers and all tape entries fit. -/
structure State.Valid (w : Nat) (s : State) : Prop where
  a : s.a.Valid w
  b : s.b.Valid w
  reg : ∀ r, s.reg r < 2^w
  tape : Fits w s.tape
  out : Fits w s.out

/-- All return addresses refer to the given code and each
saved numerical operand fits. -/
def Frame.Valid (w : Nat) (book : List Expr) : Frame → Prop
  | .next _ f q | .save f q => f ∈ book ∧ q ∈ book
  | .choose f q r => f ∈ book ∧ q ∈ book ∧ r ∈ book
  | .combine _ x => x < 2^w
  | _ => True

/-- Control is in the program or is returning a word of the right size. -/
def Phase.Valid (w : Nat) (book : List Expr) : Phase → Prop
  | .enter f p => f ∈ book ∧ p ∈ book
  | .leave x => x < 2^w

/-- Control and data are valid and all local slots fit. -/
structure Snapshot.Valid (w : Nat) (book : List Expr) (c : Snapshot) : Prop where
  pc : c.atPC.Valid w book
  frames : ∀ a ∈ c.stack, a.Valid w book
  locals : Fits w c.localWords
  state : c.data.Valid w

/-- A mark uses two pool frontiers, three board settings, the log
top and the five registers. It stores no copies of either array. -/
structure Mark where
  left : Nat
  right : Nat
  base : Nat
  rounds : Nat
  pin : Nat
  top : Nat
  reg : Reg → Nat

/-- Save the two frontiers, settings, log length and registers.
The log length is its stack pointer. -/
def mark (s : State) : Mark :=
  ⟨s.a.size,s.b.size,s.b.base,s.b.rounds,s.b.pin,s.b.pages.log.length,s.reg⟩

/-- Set the frontier. The value beyond the frontier is a convention
for the abstract array, implemented by the access check in Pool.read. -/
def Pool.trim (p : Pool) (k : Nat) : Pool :=
  ⟨k,fun i => if i ≤ k then p.atAddr i else (0,0)⟩

/-- Number of entries above a saved log pointer. -/
def popCount (m : Mark) (s : State) := s.b.pages.log.length - m.top

/-- Reset both frontiers, undo the edits, and restore the registers.
A prepared state has empty tapes. -/
def restore (m : Mark) (s : State) : State :=
  ⟨s.a.trim m.left,⟨s.b.toPool.trim m.right,m.base,m.rounds,m.pin,
    s.b.pages.undo (popCount m s)⟩,m.reg,[],[]⟩

/-- Count two words per record, four per control frame, one per local
or output, three per edit, plus registers and cursors. The whole initial tape and
the fixed program are counted separately. -/
def storage (c : Snapshot) :=
  24 + 2*(c.data.a.size+c.data.b.size) + c.data.out.length +
    4*c.stack.length + c.localWords.length + 3*c.data.b.pages.log.length

/-- A prepared bank can be recovered by restoring its frontier. -/
def Pool.Intact (a b : Pool) :=
  a.size ≤ b.size ∧ ∀ i ≤ a.size, a.atAddr i = b.atAddr i

/-- The two fixed fields of old records are preserved. Restore all
auxiliary words by undoing at most one edit per transition. The
remaining registers, frontiers and tape cursors take constant space. -/
structure State.Intact (s t : State) (i : Nat) : Prop where
  a : s.a.Intact t.a
  b : s.b.toPool.Intact t.b.toPool
  base : s.b.base ≤ t.b.base
  rows : t.b.size ≤ s.b.size + i
  edits : ∃ m ≤ i, t.b.pages.undo m = s.b.pages

/-- All intermediate configurations use only the program's code
and w-bit data. Both peak space and additional space are bounded. -/
def Safe (w code : Nat) (p : Expr) (s : State) (j limit : Nat) :=
  ∀ i ≤ j, ∃ c, advance w i (boot p s) = some c ∧ c.Valid w (text p) ∧
    s.Intact c.data i ∧
    code + s.tape.length + storage c + c.data.b.base*c.data.b.size ≤ limit ∧
    storage c ≤ storage (boot p s) + 8*i

end RangeLIS.CPU
