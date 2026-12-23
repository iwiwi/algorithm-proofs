module

public import Std

@[expose] public section

/-!
# Exact two-dimensional range LIS lengths

A query is a closed rectangle on the points of a permutation. Its answer is
the maximum length of a strictly increasing sublist inside the rectangle,
including zero. The first theorem charges a cold batch of up to n queries.
The last also bounds peak space during a sequence of smaller cold calls.
The intervening theorems give static indexes whose setup receives no queries, including
iterated-logarithmic lookup with almost-linear preparation and constant
lookup for any fixed positive exponent overhead.

The cost predicates below count a deterministic word RAM, including input,
temporary memory, and recovery of the same index after each query. Power
bounds with d quantified after the programs use one fixed program
pair and word-width rule across all d.
-/

namespace RangeLIS

/-- A point carries an index and its value. -/
structure Point where
  x : Nat
  y : Nat

/-- Closed ranges of indices and values, respectively. -/
structure Rect where
  l : Nat
  r : Nat
  a : Nat
  b : Nat

/-- Membership includes all four sides. -/
def Rect.contains (q : Rect) (p : Point) : Prop :=
  q.l ≤ p.x ∧ p.x ≤ q.r ∧ q.a ≤ p.y ∧ p.y ≤ q.b

/-- A permutation of the first n positive integers, given in index order. -/
def Permutation (n : Nat) (A : List Nat) :=
  A.Perm ((List.range n).map Nat.succ)

/-- Attach the original one-based indices. -/
def points (A : List Nat) : List Point :=
  A.zipIdx 1 |>.map fun (y, x) => ⟨x, y⟩

/-- The answer is attained, and bounds all strictly increasing sublists.
A sublist keeps the input order and need not be contiguous. -/
def Exact (P : List Point) (q : Rect) (k : Nat) : Prop :=
  let good := fun T : List Point =>
    T.Sublist P ∧ (∀ p ∈ T, q.contains p) ∧ T.Pairwise (fun u v => u.y < v.y)
  (∃ T, good T ∧ T.length = k) ∧ (∀ T, good T → T.length ≤ k)

/-- Closed rectangles in the permutation grid. Empty point intersections are allowed. -/
def Legal (n : Nat) (q : Rect) : Prop :=
  1 ≤ q.l ∧ q.l ≤ q.r ∧ q.r ≤ n ∧ 1 ≤ q.a ∧ q.a ≤ q.b ∧ q.b ≤ n

/-- The bit length of n+1, always positive. -/
def logN (n : Nat) := 1 + (n+1).log2

/-- The first two schedules grow with the input size.
The last imposes a fixed cap of 2^(r+2) levels. -/
inductive Schedule
  | regular
  | star
  | limited (r : Nat)

/-- Schedules used for uniform near-linear preprocessing. -/
def Schedule.grows (s : Schedule) := ∀ r, s ≠ .limited r

/-- Apply logN until reaching at most three or using up the fuel. -/
def starLoop : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, h => if h < 4 then 0 else starLoop k (logN h) + 1

/-- Count the iterations of logN needed to reach at most three. -/
def logStar (h : Nat) := starLoop h h

/-- Limit the number of search groups with a second log or a slower schedule. -/
def wideLimit (s : Schedule) (H : Nat) :=
  let J := logN (logN H)
  match s with
  | .regular => J
  | .limited r => min J (2^(r+2))
  | .star => min J (max 4 (logN (logStar H)/5))

/-- Choices of construction and query parameters. -/
inductive Setting
  | batch
  | middle
  | quick
  | wide (s : Schedule)

/-- Settings used for uniform near-linear preprocessing. -/
def Setting.grows (m : Setting) := ∀ r, m ≠ .wide (.limited r)

/-- Exponent in the preprocessing factor, with H logarithmic in n. -/
def setupExponent (mode : Setting) (H : Nat) :=
  match mode with
  | .batch => Nat.sqrt (2*H)
  | .middle => H.sqrt + (H.sqrt+1)/2
  | .quick => H / logN H + logN H / 2
  | .wide s => 2*(H/wideLimit s H + wideLimit s H/2)

/-- Preprocessing factor, including dictionary work. -/
def setupFactor (mode : Setting) (n : Nat) :=
  let H := logN n
  (H+2)^8 * 2^(setupExponent mode H)

/-- Worst-case work factor for a single independent query. -/
def askFactor (mode : Setting) (n : Nat) :=
  let H := logN n
  match mode with
  | .batch => (H+2)^4 * 2^(Nat.sqrt (2*H))
  | .middle => (H+2)^4 * 2^(Nat.sqrt H)
  | .quick => (H+2)^5
  | .wide s => (H+2)^2 * (wideLimit s H+2)^2 * (logN H+2)

/-- Work factor of the accelerated static lookup including
dictionary accesses and undo. The star schedule gives an
iterated logarithm times the height. -/
def swiftFactor (s : Schedule) (n : Nat) :=
  let H := logN n
  Schedule.casesOn (motive := fun _ => Nat) s
    ((H+2)*(logN (logN H)+2)^4*(logN H+2))
    ((H+2)*(logStar H+1))
    (fun _ => (H+2)*(logN (logN H)+2)^4*(logN H+2))

/-- Work factor of the accelerated construction, including
the reserved space of all dictionary rows. -/
def swiftSetupFactor (s : Schedule) (n : Nat) :=
  let H := logN n
  let m := wideLimit s H
  let u := (H/m+m/2+1)/2+1
  (H+2)^11*2^(7*u)

/-- Preprocessing and space factor with two-moment searches. -/
def packetSetupFactor (s : Schedule) (n : Nat) :=
  let H := logN n
  let m := wideLimit s H
  let u := (H/m+m/2+1)/2+1
  let B := max 4 m
  let D := H/(B*B)+1
  let r := H*32/(H/B+1)+1
  (H+2)^13 * 2^(u*23+(D+1)*r)

/-- Charged worst-case time factor for one independent query.
For the star schedule it is one plus the number of iterated
logarithms. A limited schedule has a constant bound. -/
def packetFactor (s : Schedule) (n : Nat) :=
  let H := logN n
  let m := wideLimit s H
  let raw := (m+2)^5 * 2^m
  Schedule.casesOn (motive := fun _ => Nat) s raw (logStar H+1) (fun _ => raw)

/-! A structured word RAM. Two record arrays grow one record at a time.
A record has two fixed fields and bank b has an auxiliary row.
Address zero gives the pair of zeroes. A local variable is addressed
by a fixed stack offset. Inputs are consumed from
the front and outputs are recorded with the latest word first. -/

namespace CPU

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

/-! An explicit control stack. Code fields in a frame are pointers
into the fixed program. The two stacks are indexed from their tops. -/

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

/-- The four input words of a single closed rectangle in l, r, a, b order. -/
def rectWords (q : Rect) := [q.l,q.r,q.a,q.b]

/-- Read the size and query count, then the permutation and rectangles. -/
def tape (n : Nat) (A : List Nat) (Q : List Rect) :=
  n :: Q.length :: (A ++ Q.flatMap rectWords)

/-- A generous upper bound for the fixed code, also covering offsets
and literals. It is paid once on setup or in the cold batch. -/
def Expr.mass : Expr → Nat
  | .val i | .slot i => i+8
  | .one _ p => p.mass+8
  | .two _ p q | .bind p q | .scope p q => p.mass+q.mass+8
  | .test p q r => p.mass+q.mass+r.mass+8
  | _ => 8

/-- A fixed offset plus four times the logarithmic height. -/
def bits (k n : Nat) := 2*(k + 2*logN n + 4)

/-- A linear word length. The constant width offset depends only on the two fixed programs. -/
def packetBits (k n : Nat) := bits (k + 102*logN n) n

/-- One setup or batch pays for code, I/O and 32 words per transition.
Also reserve one auxiliary row of base words per possible record.
This pays for zero initialization and bounds simultaneous space. -/
def cost (code n base steps : Nat) := code + 32*(n+1+steps) + base*(n+1+steps)

/-- Each query uses the same initialized workspace. The charge covers
its transitions and the steps needed to undo all writes. -/
def queryCost (steps : Nat) := 32*(1+steps)

/-- Cut one buffer into consecutive chunks of length at most D. The
fuel is the input size, so with D positive this reaches the end. -/
def chunks (D : Nat) : Nat → List (Rect × Nat) → List (List (Rect × Nat))
  | 0, _ => []
  | _+1, [] => []
  | k+1, x::xs => (x::xs).take D :: chunks D k ((x::xs).drop D)

/-- Number each question by its input position, starting at zero.
Scan the input once per slab number and split accepted questions
in order. Each pair carries the destination slot for one answer. -/
def jobs (n D : Nat) (Q : List Rect) :=
  (List.range (n/D+1)).flatMap fun i =>
    chunks D n (Q.zipIdx.filter fun u => (u.1.l-1)/D == i)

/-- One cold call to the worker, on a fresh tape. The program
must halt, and every run must produce the specified output and
satisfy the bounds. The extra 256(n+1) covers the controller,
the original input, copies, output slots and all dispatch work
of this call. The workspace can be released in full on return. -/
def Call (w : Nat) (p : Expr) (n : Nat) (A : List Nat) (Q : List Rect)
    (ys : List Nat) (paid : Nat) :=
  let s := CPU.start (tape n A Q)
  (∃ z r j, Halts w p s z r j) ∧
  ∀ z r j, Halts w p s z r j →
    let bill := cost p.mass n r.b.base j
    z = 0 ∧ r.tape = [] ∧ r.out = ys.reverse ∧ Safe w p.mass p s j bill ∧
    bill + 256*(n+1) = paid ∧ paid < 2^w

/-- A trace records the outputs and charges of the successive calls.
Only one job runs at a time. Store each returned word in the slot
from its input pair. Slots are direct word addresses. -/
def stores (J : List (List (Rect × Nat))) (R : List (List Nat × Nat)) :=
  (J.zip R).flatMap fun u => (u.1.map Prod.snd).zip u.2.1

/-- The output array, initially zero. One assignment per pair. -/
def scatter (m : Nat) (edits : List (Nat × Nat)) :=
  let out := edits.foldl (fun (a : Nat → Nat) z j => if j = z.1 then z.2 else a j) (fun _ => 0)
  (List.range m).map out

/-- Charge 256(n+1) per full input scan in addition to all cold
calls, including the initial call with no questions to compute D.
The input positions must be covered exactly once. Reuse the
same working memory across calls and count the largest charge. -/
def SweepLaw (w : Nat) (p : Expr) (n : Nat) (A : List Nat) (Q : List Rect)
    (timeCap spaceCap d powerCap : Nat) :=
  ∃ (D first : Nat) (R : List (List Nat × Nat)),
    0 < D ∧ D < 2^w ∧ Call w p n A [] [D] first ∧
    let J := jobs n D Q
    J.flatten.Perm Q.zipIdx ∧ J.length = R.length ∧
    (∀ z ∈ J.zip R, z.1 ≠ [] ∧ z.1.length ≤ D ∧ z.2.1.length = z.1.length ∧
      Call w p n A (z.1.map Prod.fst) z.2.1 z.2.2) ∧
    let bills := R.map Prod.snd
    let time := 256*(n+1)*(n/D+1) + first + bills.sum
    let space := bills.foldl max first
    time ≤ timeCap ∧ time ^ d ≤ powerCap ∧ space ≤ spaceCap ∧ space < 2^w ∧
    let ys := scatter Q.length (stores J R)
    ys.length = Q.length ∧ ∀ (i : Nat) (q : Rect), Q[i]? = some q →
      ∃ a, ys[i]? = some a ∧ Exact (points A) q a

end CPU

open CPU

/-- A fixed reserve bounds all question runs. It is a cost parameter
and is never an input to either program. Setup pays for all workspace
including the question reserve, before any endpoints are supplied.
The five registers and six counters in the mark suffice to restore
the exact initial state for the next question. -/
def IndexLaw (pre ask : Expr) (w n reserve d setupCap askCap setupPower askPower : Nat) (A : List Nat) :=
  let code := pre.mass + ask.mass
  let s := CPU.start (tape n A [])
  (∃ z t j, Halts w pre s z t j) ∧
  ∀ z t j, Halts w pre s z t j →
    let budget := cost code n t.b.base (j+reserve)
    z = 0 ∧ t.tape = [] ∧ t.out = [] ∧
    Safe w code pre s j budget ∧ budget < 2^w ∧
    budget ≤ setupCap ∧ budget ^ d ≤ setupPower ∧
    queryCost reserve ≤ askCap ∧ queryCost reserve ^ d ≤ askPower ∧
    ∀ q, Legal n q →
      let v := {t with tape := rectWords q}
      (∃ y r i, Halts w ask v y r i) ∧
      ∀ y r i, Halts w ask v y r i →
        Exact (points A) q y ∧ r.tape = [] ∧ r.out = [] ∧
        r.b.base = t.b.base ∧ Safe w code ask v i budget ∧ i ≤ reserve ∧
        popCount (mark t) r ≤ i ∧ restore (mark t) r = t

/-- Return the optimum and emit, in input order, the values of one
attaining sublist. A permutation has exactly one occurrence of each value. -/
def Reports (P : List Point) (q : Rect) (k : Nat) (values : List Nat) :=
  Exact P q k ∧ ∃ T : List Point, T.Sublist P ∧ (∀ p ∈ T, q.contains p) ∧
    T.Pairwise (fun u v => u.y < v.y) ∧ T.length = k ∧ T.map Point.y = values

/-- Setup also reserves space for a maximum-size output. The separate
charge for expansion is at most 384 transitions per reported value plus
384 transitions. Outputs are stored in reverse emission order. -/
def ReportingLaw (pre ask : Expr) (w n reserve d setupCap askCap setupPower askPower : Nat) (A : List Nat) :=
  let code := pre.mass + ask.mass
  let s := CPU.start (tape n A [])
  (∃ z t j, Halts w pre s z t j) ∧
  ∀ z t j, Halts w pre s z t j →
    let budget := cost code n t.b.base (j+(reserve+384*(n+1)))
    z = 0 ∧ t.tape = [] ∧ t.out = [] ∧
    Safe w code pre s j budget ∧ budget < 2^w ∧
    budget ≤ setupCap ∧ budget ^ d ≤ setupPower ∧
    queryCost reserve ≤ askCap ∧ queryCost reserve ^ d ≤ askPower ∧
    ∀ q, Legal n q →
      let v := {t with tape := rectWords q}
      (∃ y r i, Halts w ask v y r i) ∧
      ∀ y r i, Halts w ask v y r i →
        Reports (points A) q y r.out.reverse ∧ r.tape = [] ∧
        r.b.base = t.b.base ∧ Safe w code ask v i budget ∧ i ≤ reserve + 384*(y+1) ∧
        popCount (mark t) r ≤ i ∧ restore (mark t) r = t

/-- One fixed word program returns all strict rectangle LIS lengths in
order. The input includes up to n legal closed rectangles. Charge the
cold run, including preprocessing, input, output, stack and arrays.
The total cost is (n+1)^(1+o(1)). For example d=4 gives exponent 5/4.
Both the program and the word-width offset are independent of d. -/
theorem range_lis :
    ∃ (p : Expr) (k C : Nat), 0 < C ∧ ∀ d : Nat, ∃ D : Nat, 0 < D ∧
      ∀ (n : Nat) (A : List Nat) (Q : List Rect),
        Permutation n A → Q.length ≤ n → (∀ q ∈ Q, Legal n q) →
        let w := bits k n
        let s := CPU.start (tape n A Q)
        (∃ z t j, Halts w p s z t j) ∧
        ∀ z t j, Halts w p s z t j →
          z = 0 ∧ t.tape = [] ∧
          (∃ ys : List Nat, t.out = ys.reverse ∧ ys.length = Q.length ∧
            ∀ (i : Nat) (q : Rect), Q[i]? = some q →
              ∃ a, ys[i]? = some a ∧ Exact (points A) q a) ∧
          Safe w p.mass p s j (cost p.mass n t.b.base j) ∧
          cost p.mass n t.b.base j < 2^w ∧
          cost p.mass n t.b.base j ≤ C*(n+1)*setupFactor .batch n ∧
          cost p.mass n t.b.base j ^ d ≤ D*(n+1)^(d+1) := by
  sorry

/-- Preprocessing receives the permutation with no queries. All
independent questions start on the same prepared state and supply
just four endpoints. Each answer fits one word. There is no limit on
the number of questions. The wide setting gives a squared logarithm
times iterated logarithms per question in the worst case. -/
theorem static_range_lis :
    ∀ mode : Setting, mode.grows → ∃ (pre ask : Expr) (k C : Nat) (reserve : Nat → Nat),
      0 < C ∧ ∀ d : Nat, ∃ D : Nat, 0 < D ∧
      ∀ (n : Nat) (A : List Nat), Permutation n A →
        IndexLaw pre ask (bits k n) n (reserve n) d
          (C*(n+1)*setupFactor mode n) (C*askFactor mode n)
          (D*(n+1)^(d+1)) (D*(n+1)) A := by
  sorry

/-- A faster independent lookup using the captured witnesses.
Both schedules take (n+1)^(1+o(1)) setup. The star schedule
answers each query in O((H+2)(logStar H+1)) worst-case time
for H = logN n. Both bounds include dictionary work. -/
theorem accelerated_range_lis :
    ∀ sched : Schedule, sched.grows → ∃ (pre ask : Expr) (k C : Nat) (reserve : Nat → Nat),
      0 < C ∧ ∀ d : Nat, ∃ D : Nat, 0 < D ∧
      ∀ (n : Nat) (A : List Nat), Permutation n A →
        IndexLaw pre ask (bits k n) n (reserve n) d
          (C*(n+1)*swiftSetupFactor sched n) (C*swiftFactor sched n)
          (D*(n+1)^(d+1)) (D*(logN n+2)^(d+1)) A := by
  sorry

/-- Uniform near-linear preprocessing with a sublogarithmic
worst-case charge per question. In particular the star schedule
gives O(1 + logStar (logN n)), including memory restoration. -/
theorem packet_range_lis :
    ∀ sched : Schedule, sched.grows → ∃ (pre ask : Expr) (k C : Nat) (reserve : Nat → Nat),
      0 < C ∧
      (∀ c : Nat, ∃ N, ∀ n, N ≤ n → c*(C*packetFactor sched n) ≤ logN n) ∧
      ∀ d : Nat, ∃ D : Nat, 0 < D ∧
      ∀ (n : Nat) (A : List Nat), Permutation n A →
        IndexLaw pre ask (packetBits k n) n (reserve n) d
          (C*(n+1)*packetSetupFactor sched n) (C*packetFactor sched n)
          (D*(n+1)^(d+1)) (D*(logN (logN n)+2)^(d+1)) A := by
  sorry

/-- For every fixed positive d, a static index with constant
worst-case query time and O((n+1)^(1+1/d)) preprocessing and space.
The programs, constants and word-width offset may depend on d. -/
theorem constant_range_lis :
    ∀ d : Nat, 0 < d →
      ∃ (pre ask : Expr) (k C D : Nat) (reserve : Nat → Nat),
        0 < C ∧ 0 < D ∧ ∀ (n : Nat) (A : List Nat), Permutation n A →
          IndexLaw pre ask (packetBits k n) n (reserve n) d
            (D*(n+1)^2) C (D*(n+1)^(d+1)) (C^d) A := by
  sorry

/-- Emit one optimal chain, in addition to returning its length.
The star schedule gives worst-case time O(1 + logStar (logN n) + k)
for k emitted values, with uniform near-linear setup and space. -/
theorem reporting_range_lis :
    ∀ sched : Schedule, sched.grows → ∃ (pre ask : Expr) (k C : Nat) (reserve : Nat → Nat),
      0 < C ∧
      (∀ c : Nat, ∃ N, ∀ n, N ≤ n → c*(C*packetFactor sched n) ≤ logN n) ∧
      ∀ d : Nat, ∃ D : Nat, 0 < D ∧
      ∀ (n : Nat) (A : List Nat), Permutation n A →
        ReportingLaw pre ask (packetBits k n) n (reserve n) d
          (C*(n+1)*packetSetupFactor sched n) (C*packetFactor sched n)
          (D*(n+1)^(d+1)) (D*(logN (logN n)+2)^(d+1)) A := by
  sorry

/-- For each fixed positive d, O((n+1)^(1+1/d)) preprocessing
and space suffice for O(1+k) worst-case time to return the optimum
and emit its k values. The two programs may depend on d. -/
theorem output_linear_range_lis :
    ∀ d : Nat, 0 < d →
      ∃ (pre ask : Expr) (k C D : Nat) (reserve : Nat → Nat),
        0 < C ∧ 0 < D ∧ ∀ (n : Nat) (A : List Nat), Permutation n A →
          ReportingLaw pre ask (packetBits k n) n (reserve n) d
            (D*(n+1)^2) C (D*(n+1)^(d+1)) (C^d) A := by
  sorry

/-- A fixed offline program with almost-linear total time and
O((n+1) log^3(n+2)) peak words. The worker computes the slab width,
then processes each chunk independently. The charge includes all
scans, rebuilding, calls and placement in the original order. -/
theorem range_lis_space :
    ∃ (p : Expr) (k C : Nat), 0 < C ∧ ∀ d : Nat, ∃ D : Nat, 0 < D ∧
      ∀ (n : Nat) (A : List Nat) (Q : List Rect),
        Permutation n A → Q.length ≤ n → (∀ q ∈ Q, Legal n q) →
        SweepLaw (bits k n) p n A Q
          (C*(n+1)*setupFactor .batch n) (C*(n+1)*(logN n+2)^3)
          d (D*(n+1)^(d+1)) := by
  sorry

end RangeLIS
