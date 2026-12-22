module

public import Std

@[expose] public section

/-!
# Fully dynamic longest increasing subsequences with near-square-root update time

Theorem 1.1. Read `uniform_dynamic_lis` and `Guarantee` at the end for the
quantifiers. The model below specifies a transition system, including its
cold start. A step has unit cost. All functions which scan lists or arrays
to express the specification are outside that transition system.
-/

set_option autoImplicit false

namespace DynamicLIS
variable {α K : Type}

/-- The reported number is attained and is an upper bound on all strictly
increasing subsequences. The machine need only give the length. -/
def Exact [LT α] (w : List α) (n : Nat) : Prop :=
  (∃ z : List α, z.Sublist w ∧ z.Pairwise (· < ·) ∧ z.length = n) ∧
  ∀ z : List α, z.Sublist w → z.Pairwise (· < ·) → z.length ≤ n

/-- An edit supplies its rank and, except for deletion, a new key. -/
inductive Edit (α : Type) where
  | insert (rank : Nat) (value : α)
  | delete (rank : Nat)
  | substitute (rank : Nat) (value : α)
  deriving Repr

/-- Ranks are zero based. Insertion may use the last gap. The fixed
capacity `n` can be zero, and substitution need not change the key. -/
def Edit.legal (e : Edit α) (n : Nat) (w : List α) : Prop :=
  w.length ≤ n ∧ match e with
  | .insert i _ => i ≤ w.length ∧ w.length < n
  | .delete i | .substitute i _ => i < w.length

/-- Keep the prefix and suffix outside the edit, shifting ranks as needed. -/
def Edit.apply (e : Edit α) (w : List α) : List α :=
  match e with
  | .insert i x => w.take i ++ x :: w.drop i
  | .delete i => w.take i ++ w.drop (i+1)
  | .substitute i x => w.take i ++ x :: w.drop (i+1)

/-- Bit length of the positive integer `b+1`. -/
def logFactor (b : Nat) := Nat.log2 (b+1) + 1

/-! ## Words and primitive operations

A word is a tagged integer, key or address. The only operation which
inspects key values is a strict comparison. `Heap` is a read view.
The actual arrays and their access rules are specified below. -/
namespace Machine

/-- Primitive instructions, including just one key comparison. -/
inductive Op where
  | copy | zero | one | left | right | isPair | isKey
  | add | sub | mul | half | le | lt | eq | lessKey
  deriving DecidableEq, Repr

/-- Tagged word containing a signed integer, atomic key or pair address. -/
inductive Ref (K : Type) where
  | num : Int → Ref K
  | key : K → Ref K
  | ptr : Nat → Ref K

/-- Read interface with a live prefix of pairs. -/
structure Heap (K : Type) where
  used : Nat
  read : Nat → Ref K × Ref K

/-- Only the integer zero denotes false. -/
def Ref.truth : Ref K → Bool
  | .num x => decide (x≠0)
  | _ => true

/-- Encode a Boolean as a zero or one. -/
def Ref.ofBool (b : Bool) : Ref K := .num (if b then 1 else 0)

/-- Integer magnitudes are at most `W` and addresses are below `n`. -/
def Sized (W n : Nat) : Ref K → Prop
  | .num x => x.natAbs≤W
  | .key _ => True
  | .ptr i => i<n

/-- Both fields of every live pair fit and point only into the live prefix. -/
def Clean (W : Nat) (h : Heap K) :=
  ∀ i,i<h.used → Sized W h.used (h.read i).1 ∧ Sized W h.used (h.read i).2

variable [LT K] [DecidableLT K]

/-- Apply a primitive to two fields, returning zero on a type mismatch. -/
def Op.regPair (op : Op) (x y : Ref K) : Ref K :=
  match op,x,y with
  | .left,a,_ => a
  | .right,_,b => b
  | .isPair,_,_ => .num 1
  | .add,.num a,.num b => .num (a+b)
  | .sub,.num a,.num b => .num (a-b)
  | .mul,.num a,.num b => .num (a*b)
  | .le,.num a,.num b => .ofBool (decide (a≤b))
  | .lt,.num a,.num b => .ofBool (decide (a<b))
  | .eq,.num a,.num b => .ofBool (decide (a=b))
  | .lessKey,.key a,.key b => .ofBool (decide (a<b))
  | _,_,_ => .num 0

/-- Evaluate one primitive on a register with at most one pair read. -/
def Op.register (op : Op) (h : Heap K) (p : Ref K) : Ref K :=
  match op,p with
  | .copy,x => x
  | .one,_ => .num 1
  | .isKey,.key _ => .num 1
  | .half,.num x => .num (x/2)
  | o,.ptr i => o.regPair (h.read i).1 (h.read i).2
  | _,_ => .num 0

end Machine

namespace Square
open Machine

/-- Bound on magnitudes of integer payloads. Addresses and control
counters have separate bounds. -/
def limit (b : Nat) := 16*(b+1)^2

/-- Requested gap or position. -/
def rankOf : Edit K → Nat
  | .insert i _ | .delete i | .substitute i _ => i

/-- Key to write, absent for deletion. -/
def valueOf : Edit K → Option K
  | .insert _ A | .substitute _ A => some A
  | .delete _ => none

/-- Flag distinguishing substitution from insertion. -/
def isSub : Edit K → Bool
  | .substitute .. => true
  | _ => false

namespace Dual

/-- Encode absence by a tagged integer distinct from every key. -/
def atom : Option K → Ref K
  | some key => .key key
  | none => .num 0

/-- Read view of a bank and its root. -/
structure Region (K : Type) where
  heap : Heap K
  root : Ref K

/-- Read views of both generations. -/
structure Store (K : Type) where
  live : Region K
  shadow : Region K

/-- Empty heap with zero reads and a zero root. -/
def Region.fresh : Region K := ⟨⟨0,fun _ => (.num 0,.num 0)⟩,.num 0⟩

/-- Read the root pair, defaulting to two zeros for a nonpointer. -/
def Region.read (R : Region K) : Ref K × Ref K :=
  match R.root with
  | .ptr i => R.heap.read i
  | _ => (.num 0,.num 0)

/-- Follow the first field, keeping the same heap. -/
def Region.fst (R : Region K) : Region K := ⟨R.heap,R.read.1⟩

/-- Nonnegative integer at the first field of the live root. -/
def Store.report (D : Store K) :=
  match D.live.fst.root with
  | .num i => i.toNat
  | _ => 0

/-- Interpret the root as a natural number, defaulting to zero. -/
def Region.asNat (R : Region K) : Nat :=
  match R.root with
  | .num k => k.toNat
  | _ => 0

/-- The least positive integer whose square covers the capacity. -/
structure Scale (n b : Nat) : Prop where
  pos : 0<b
  covers : n≤b*b
  first : ∀ i,0<i → i<b → i*i<n

/-- The live prefix and the root respect the payload and pointer bounds. -/
def Region.safe (R : Region K) (W : Nat) :=
  Clean W R.heap ∧ Sized W R.heap.used R.root

/-- Space scale, the product of `n+1` and its squared bit length. -/
def scaleWords (n : Nat) := (logFactor n)^2*(n+1)

/-- Number of pair slots reserved in each bank. -/
def arena (n : Nat) := 80000000000*scaleWords n

end Dual

namespace RAM
open Dual

/-! ## Storage

A bank has a root and a buffer of pairs. The prefix of length `used`
is live. Discarding a bank changes the prefix length in constant time.
A read of the answer uses the root address and one field of one pair. -/
/-- One pair, occupying two words. -/
abbrev Cell (K : Type) := Ref K × Ref K

/-- Initial contents of one slot. -/
def nullCell : Cell K := (.num 0,.num 0)

/-- Reserved array with the length of its active prefix. -/
structure Buffer (K : Type) where
  cells : Array (Cell K)
  used : Nat
  cut : used≤cells.size

/-- Read a pair, using a total default outside the reservation. -/
def Buffer.read (B : Buffer K) (i : Nat) := B.cells[i]?.getD nullCell

/-- Expose the prefix length and indexed reads. -/
def Buffer.view (B : Buffer K) : Heap K := ⟨B.used,B.read⟩

/-- Mark all slots unused without clearing them. -/
def Buffer.reset (B : Buffer K) : Buffer K := ⟨B.cells,0,Nat.zero_le _⟩

/-- Write at the first unused slot. Guards exclude the growth branch. -/
def Buffer.push (B : Buffer K) (r w : Ref K) : Buffer K :=
  if h : B.used<B.cells.size then
    ⟨B.cells.set B.used (r,w) h,B.used+1,by rw [Array.size_set];exact h⟩
  else
    ⟨B.cells.push (r,w),B.used+1,by rw [Array.size_push];exact Nat.succ_le_succ B.cut⟩

/-- An unused array of zero pairs. The controller starts with size zero. -/
def Buffer.zero (cap : Nat) : Buffer K :=
  ⟨Array.replicate cap nullCell,0,Nat.zero_le _⟩

/-- A zero array has the designated empty view at any size. -/
theorem Buffer.view_zero (cap : Nat) :
    (Buffer.zero (K:=K) cap).view=Region.fresh.heap := by
  simp only [zero,view,Region.fresh,Heap.mk.injEq,true_and]
  funext i
  simp only [read,Array.getElem?_replicate]
  split <;> rfl

/-- One array with a distinguished root word. -/
structure Bank (K : Type) where
  mem : Buffer K
  root : Ref K

/-- Both banks returned to the client between operations. -/
structure Storage (K : Type) where
  live : Bank K
  shadow : Bank K

/-- Forget the reservation size but retain read access. -/
def Bank.view (R : Bank K) : Region K := ⟨R.mem.view,R.root⟩

/-- Expose both rooted read views. -/
def Storage.view (D : Storage K) : Store K := ⟨D.live.view,D.shadow.view⟩

/-- Decode the length from the live bank. -/
def Storage.report (D : Storage K) := D.view.report

/-- Bank under initialization with no live pairs and all entries zero. -/
structure Blank (K : Type) where
  mem : Buffer K
  empty : mem.view=Region.fresh.heap

/-- Empty reservation used at size zero to start filling. -/
def Blank.allocate (cap : Nat) : Blank K := ⟨.zero cap,Buffer.view_zero _⟩

/-- Set a blank bank's root to zero. -/
def Blank.bank (Q : Blank K) : Bank K := ⟨Q.mem,.num 0⟩

/-- Retire a generation by resetting its buffer and root. -/
def Bank.discard (R : Bank K) : Bank K := ⟨R.mem.reset,.num 0⟩

/-- Push a pair with second field equal to the old root. -/
def Bank.cons (R : Bank K) (r : Ref K) : Bank K :=
  ⟨R.mem.push r R.root,.ptr R.mem.used⟩

/-- Replace the root by its first field. -/
def Bank.fst (R : Bank K) : Bank K := ⟨R.mem,R.view.read.1⟩

/-- Replace the root by its second field. -/
def Bank.snd (R : Bank K) : Bank K := ⟨R.mem,R.view.read.2⟩

/-- Package a request together with the current root in three pairs. -/
def Bank.withEdit (R : Bank K) (ed : Edit K) :=
  let sub : Bank K := ⟨R.mem,.ofBool (isSub ed)⟩
  let E := (sub.cons (.num (rankOf ed))).cons (atom (valueOf ed))
  Bank.cons ⟨E.mem,R.root⟩ E.root

/-- Package a batch, its parameter, a flag and the previous root. -/
def Bank.withPacket (R : Bank K) (flag cap words : Ref K) : Bank K :=
  ((Bank.cons ⟨R.mem,words⟩ cap).cons flag).cons R.root

/-- Initialize exactly one more slot. -/
def Blank.grow (P : Blank K) : Blank K :=
  ⟨⟨P.mem.cells.push nullCell,0,Nat.zero_le _⟩,by
    simp only [Buffer.view,Region.fresh,Heap.mk.injEq,true_and]
    funext j
    simp only [Buffer.read,Array.getElem?_push]
    split
    · rfl
    · exact congrArg (fun h => h.read j) P.empty⟩

/-- Suspended controller state during a processor call. -/
inductive Frame (K : Type) where
  | boot (other : Blank K)
  | front (ed : Edit K) (live : Bank K)
  | serve (shadow : Bank K)
  | extend (live : Bank K) (last : Bool)

/-- On the last step of a round exchange banks and discard the old data. -/
def switch (R S : Bank K) (last : Bool) : Storage K :=
  if last then ⟨S,R.discard⟩ else ⟨R,S⟩

/-- Reservation held apart from the running processor. -/
def Frame.other : Frame K → Buffer K
  | .boot Q => Q.mem
  | .front _ R | .serve R | .extend R _ => R.mem

/-! ## Numeric program

Instructions use addresses in one finite ROM. The stack stores return
addresses and saved operands. Each step below either dispatches one
instruction or handles a return. `fix` sets the recursion address. -/
/-- Primitive, sequence, pair, branch or recursion instruction. -/
inductive Instruction where
  | op (o : Op)
  | seq (a c : Nat)
  | pair (a c : Nat)
  | branch (a c d : Nat)
  | fix (a : Nat)
  | again

/-- Every explicit destination is a ROM address. -/
def Instruction.fits (n : Nat) : Instruction → Prop
  | .op _ | .again => True
  | .seq a c | .pair a c => a<n ∧ c<n
  | .branch a c d => a<n ∧ c<n ∧ d<n
  | .fix a => a<n

/-- One continuation, using at most five words including its tag. -/
inductive Return (K : Type) where
  | next (proc pc : Nat)
  | right (proc pc : Nat) (r : Ref K)
  | collect (r : Ref K)
  | branch (proc yes no : Nat) (r : Ref K)

/-- Running control with recursion address, PC and argument, or a result. -/
inductive Register (K : Type) where
  | run (proc pc : Nat) (r : Ref K)
  | ret (r : Ref K)

/-- Saved code addresses and operands fit their respective ranges. -/
def Return.bounded (W m n : Nat) : Return K → Prop
  | .next i j => i<n ∧ j<n
  | .right i j x => i<n ∧ j<n ∧ Sized W m x
  | .collect x => Sized W m x
  | .branch i j k x => i<n ∧ j<n ∧ k<n ∧ Sized W m x

/-- Check the program counters and current argument or result. -/
def Register.bounded (W m n : Nat) : Register K → Prop
  | .run i j x => i<n ∧ j<n ∧ Sized W m x
  | .ret x => Sized W m x

/-- Active array, return stack and control register. -/
structure Processor (K : Type) where
  mem : Buffer K
  stack : List (Return K)
  ctrl : Register K

/-- Check live data, current control and all saved continuations. -/
def Processor.valid (W n : Nat) (s : Processor K) :=
  Clean W s.mem.view ∧ s.ctrl.bounded W s.mem.used n ∧
    ∀ r∈s.stack,r.bounded W s.mem.used n

variable [LT K] [DecidableLT K]

/-- Fetch one instruction or process the top continuation. -/
def Processor.step (rom : Array Instruction) : Processor K → Processor K
  | ⟨B,l,.run s pc x⟩ =>
    match rom[pc]?.getD .again with
    | .op o => ⟨B,l,.ret (o.register B.view x)⟩
    | .seq a b => ⟨B,.next s b::l,.run s a x⟩
    | .pair a b => ⟨B,.right s b x::l,.run s a x⟩
    | .branch a b c => ⟨B,.branch s b c x::l,.run s a x⟩
    | .fix a => ⟨B,l,.run a a x⟩
    | .again => ⟨B,l,.run s s x⟩
  | ⟨B,.next s a::l,.ret x⟩ => ⟨B,l,.run s a x⟩
  | ⟨B,.right s a y::l,.ret x⟩ => ⟨B,.collect x::l,.run s a y⟩
  | ⟨B,.collect y::l,.ret x⟩ => ⟨B.push y x,l,.ret (.ptr B.used)⟩
  | ⟨B,.branch s a b y::l,.ret x⟩ => ⟨B,l,.run s (if x.truth then a else b) y⟩
  | ⟨B,[],.ret x⟩ => ⟨B,[],.ret x⟩

/-- ROM and the five program addresses used by the controller. -/
structure Layout where
  rom : Array Instruction
  zero : Nat
  boot : Nat
  front : Nat
  serve : Nat
  extend : Nat

/-- Entry points and all destinations lie in the ROM. -/
def Layout.valid (k : Layout) : Prop :=
  k.zero<k.rom.size ∧ k.boot<k.rom.size ∧ k.front<k.rom.size ∧
    k.serve<k.rom.size ∧ k.extend<k.rom.size ∧
    ∀ i,i<k.rom.size → ∃ op,k.rom[i]?=some op ∧ op.fits k.rom.size

/-- Enter with an empty stack and the bank root as argument. -/
def Layout.enter (k : Layout) (pc : Nat) (R : Bank K) : Processor K :=
  ⟨R.mem,[],.run k.zero pc R.root⟩

/-- A return with no continuation finishes the call. -/
def Processor.halted (s : Processor K) : Bool :=
  match s.ctrl,s.stack with
  | .ret _,[] => true
  | _,_ => false

/-- Use the result as the new root on return. -/
def Processor.returned (s : Processor K) : Bank K :=
  match s.ctrl with
  | .ret r => ⟨s.mem,r⟩
  | _ => ⟨s.mem,.num 0⟩

/-! ## Fixed controller

The input is consumed one key at a time. Planning counts doublings.
Each fill step initializes one cell in each reservation. The controller
chooses a block scale by successive squares and invokes the program
at fixed entry points. A transfer processes one pair at a time. -/
/-- Complete numeric state at a transition boundary. -/
inductive Engine (K : Type) where
  | plan (n : Nat) (input : List K) (power bits : Nat)
  | fill (n : Nat) (input : List K) (todo : Nat) (P Q : Blank K)
  | choose (n b : Nat) (todo : List K) (P Q : Blank K)
  | load (b : Nat) (todo : List K) (data : Bank K) (Q : Blank K)
  | beginEdit (D : Storage K) (ed : Edit K)
  | run (mode : Frame K) (s : Processor K)
  | transfer (live shadow : Bank K) (last : Bool) (cap : Nat) (src acc : Ref K)
  | done (D : Storage K) (answer : Nat)

/-- Start with just the capacity and the input. -/
def Engine.init (n : Nat) (xs : List K) := Engine.plan n xs 1 0

/-- Completed state exposing the current length. -/
def Engine.returned (D : Storage K) := Engine.done D D.report

/-- Test whether a reply has been produced. -/
def Engine.complete : Engine K → Bool
  | .done .. => true
  | _ => false

/-- Resume the controller after a processor call. -/
def Engine.dispatch (k : Layout) (mode : Frame K) (R : Bank K) : Engine K :=
  match mode with
  | .boot Q => returned ⟨R,Q.bank⟩
  | .front ed live => .run (.serve R.snd) (k.enter k.serve ((live.cons R.fst.root).withEdit ed))
  | .serve shadow =>
    .transfer R.fst shadow R.snd.fst.root.truth R.snd.snd.fst.view.asNat R.snd.snd.snd.root (.num 0)
  | .extend live last => returned (switch live R last)

/-- One RAM transition. Arrays model direct addressing and in-place
updates. A stack action and a bounded number of word operations, including
integer multiplication and key comparison, cost constant time. -/
def Engine.step (k : Layout) : Engine K → Engine K
  | .plan n xs p j =>
    if p≤n+1 then .plan n xs (p+p) (j+1)
    else .fill n xs (80000000000*(j*j)*(n+1)) (.allocate 0) (.allocate 0)
  | .fill n xs 0 P Q => .choose n 1 xs P Q
  | .fill n xs (t+1) P Q => .fill n xs t P.grow Q.grow
  | .choose n b xs P Q =>
    if n≤b*b then .load b xs P.bank Q else .choose n (b+1) xs P Q
  | .load b (A::xs) R Q => .load b xs (R.cons (.key A)) Q
  | .load b [] R Q => .run (.boot Q) (k.enter k.boot (R.cons (.num b)))
  | .beginEdit D ed => .run (.front ed D.live) (k.enter k.front (D.shadow.withEdit ed))
  | .run mode s =>
    if s.halted then dispatch k mode s.returned else .run mode (s.step k.rom)
  | .transfer live shadow last b (.ptr i) acc =>
    let cell := live.mem.read i
    .transfer live ⟨shadow.mem.push cell.1 acc,shadow.root⟩ last b cell.2 (.ptr shadow.mem.used)
  | .transfer live shadow last b _ acc =>
    .run (.extend live last) (k.enter k.extend (shadow.withPacket (.ofBool last) (.num b) acc))
  | .done D len => .done D len

/-- Iterate the deterministic transition exactly the given number of times. -/
def Engine.runFor (k : Layout) (s : Engine K) : Nat → Engine K
  | 0 => s
  | t+1 => (s.step k).runFor k t

/-- Reserve 48 words for the controller and temporaries. Count both
reservations in full, including discarded slots, unconsumed input,
six processor words and five words per stack frame where applicable. -/
def Engine.dataWords (s : Engine K) : Nat :=
  48 + match s with
  | .plan _ xs _ _ => xs.length
  | .fill _ xs _ U V | .choose _ _ xs U V =>
    xs.length+2*(U.mem.cells.size+V.mem.cells.size)
  | .load _ xs R Q => xs.length+2*(R.mem.cells.size+Q.mem.cells.size)
  | .beginEdit D _ | .done D _ =>
    2*(D.live.mem.cells.size+D.shadow.mem.cells.size)
  | .run mode cpu =>
    2*(cpu.mem.cells.size+mode.other.cells.size)+5*cpu.stack.length+6
  | .transfer R S _ _ _ _ => 2*(R.mem.cells.size+S.mem.cells.size)

/-- Add the four words of each ROM entry to the data footprint. -/
def Engine.words (k : Layout) (s : Engine K) := s.dataWords+4*k.rom.size

/-- Require processor validity whenever the processor runs. -/
def Engine.control (k : Layout) (W : Nat) : Engine K → Prop
  | .run _ cpu => cpu.valid W k.rom.size
  | _ => True

/-- Check even retired cells, allowing stale pointers inside the reservation.
The processor separately checks pointers in the live prefix. -/
def AllWords (W : Nat) (B : Buffer K) :=
  ∀ i,Sized W B.cells.size (B.read i).1 ∧ Sized W B.cells.size (B.read i).2

/-- Both arrays have bounded contents throughout their reservations. -/
def Storage.packed (W : Nat) (D : Storage K) := AllWords W D.live.mem ∧ AllWords W D.shadow.mem

/-- Check every reserved word at the current stage of the machine. -/
def Engine.packed (W : Nat) : Engine K → Prop
  | .plan .. => True
  | .fill _ _ _ U V | .choose _ _ _ U V => AllWords W U.mem ∧ AllWords W V.mem
  | .load _ _ R Q => AllWords W R.mem ∧ AllWords W Q.mem
  | .beginEdit D _ | .done D _ => D.packed W
  | .run mode s => AllWords W s.mem ∧ AllWords W mode.other
  | .transfer R S _ _ _ _ => AllWords W R.mem ∧ AllWords W S.mem

/-! ## Time bounds and interaction

The logarithm factor is one plus the floor of log base two of `n+1`.
One constant works for all capacities, key types and histories. -/
/-- Common budget for initialization steps and peak words. -/
def nearLinear (C n : Nat) := C*(logFactor n)^2*(n+1)

/-- Worst-case steps through the reply to a single edit. -/
def squareRoot (C n b : Nat) := C*(logFactor n)^2*b

/-- Stop on the first completed transition, with the stored length. -/
def Reply (code : Layout) (s : Engine K) (t : Nat) (D : Storage K) :=
  s.runFor code t=.done D D.report ∧ ∀ i,i<t → (s.runFor code i).complete=false

/-- The next operation may depend on every earlier observation.
The horizon bounds the number of edits, with early stopping allowed. -/
inductive Policy (K : Type) (n : Nat) : List K → Nat → Type where
  | stop {w : List K} {h : Nat} : Policy K n w h
  | send {w : List K} {h : Nat} (ed : Edit K) (ok : ed.legal n w)
      (more : Nat → Storage K → Policy K n (ed.apply w) h) : Policy K n w (h+1)

/-- Any pointer used here must address a live, allocated cell. -/
def InBounds (B : Buffer K) (r : Ref K) :=
  ∀ i,r=.ptr i → i<B.used ∧ i<B.cells.size

/-- Check every pointer followed on return from a call. -/
def Frame.readable (R : Bank K) : Frame K → Prop
  | .boot _ | .front .. => InBounds R.mem R.root
  | .serve _ => InBounds R.mem R.root ∧ InBounds R.snd.mem R.snd.root ∧
      InBounds R.snd.snd.mem R.snd.snd.root
  | .extend S _ => InBounds R.mem R.root ∧ InBounds S.mem S.root

/-- The next `k` pair writes fit in the existing reservation. -/
def Room (B : Buffer K) (k : Nat) := B.used+k≤B.cells.size

/-- Reserve space for the controller writes after a call. -/
def Frame.writable : Frame K → Prop
  | .front _ live => Room live.mem 4
  | _ => True

/-! ## Safety and cost at every transition -/

/-- The ROM uses four words per instruction. Five bank lengths also cover
the two arrays of pairs, the input, registers and stack. -/
def peak (code : Layout) (n : Nat) := 5*arena n + 4*code.rom.size

/-- Every program read through a pointer is within the active prefix. -/
def Processor.reads (u : Processor K) :=
  match u.ctrl with
  | .run _ _ p => InBounds u.mem p
  | .ret _ => True

/-- Returning to a collector allocates one pair. -/
def Processor.stores (u : Processor K) :=
  match u.ctrl,u.stack with
  | .ret _,.collect _::_ => 1
  | _,_ => 0

/-- Live pair fields in the bank held across a processor call. -/
def Frame.held : Frame K → Nat
  | .boot _ => 0
  | .front _ R | .serve R | .extend R _ => 2*R.mem.used

/-- Bounds on suspended controller data, including a saved rank. -/
def Frame.bounded (W : Nat) : Frame K → Prop
  | .boot _ => True
  | .front e R => rankOf e≤W ∧ R.view.safe W
  | .serve R | .extend R _ => R.view.safe W

/-- Both reservations keep their full sizes after initialization. -/
def Fixed (n : Nat) (R S : Buffer K) :=
  R.cells.size = arena n ∧ S.cells.size = arena n

/-- Check the sizes of all controller fields, both reservations, reads and writes.
During fill the count still to write plus the initialized prefix is exactly the
reservation. After fill no push may enter the array-growing fallback. -/
def Engine.guarded (n W : Nat) : Engine K → Prop
  | .plan m xs p j => m=n ∧ xs.length≤n ∧ p≤2*(n+1) ∧ j≤logFactor n
  | .fill m xs t U V =>
      m=n ∧ xs.length≤n ∧ t+U.mem.cells.size=arena n ∧ t+V.mem.cells.size=arena n ∧
      (0<t → U.mem.cells.size<arena n ∧ V.mem.cells.size<arena n)
  | .choose m b xs U V => Fixed n U.mem V.mem ∧
      m≤W ∧ b≤W ∧ b*b≤W ∧ xs.length≤W
  | .load b xs R V => Fixed n R.mem V.mem ∧ Room R.mem 1 ∧
      b≤W ∧ xs.length≤W ∧ R.view.safe W
  | .beginEdit D e => Fixed n D.live.mem D.shadow.mem ∧ Room D.shadow.mem 3 ∧
      D.live.view.safe W ∧ D.shadow.view.safe W ∧ rankOf e≤W
  | .run f u => Fixed n u.mem f.other ∧ f.bounded W ∧ u.reads ∧ f.readable u.returned ∧
      (if u.halted then f.writable else Room u.mem u.stores)
  | .transfer R S _ b src acc => Fixed n R.mem S.mem ∧ InBounds R.mem src ∧
      Room S.mem (match src with | .ptr _ => 1 | _ => 3) ∧
      R.view.safe W ∧ S.view.safe W ∧ b≤W ∧
      Sized W R.mem.used src ∧ Sized W S.mem.used acc
  | .done D r => Fixed n D.live.mem D.shadow.mem ∧ InBounds D.live.mem D.live.root ∧
      D.live.view.safe W ∧ D.shadow.view.safe W ∧ r≤W

/-- Separate allowance for active data once the processor workspace exists. -/
def Engine.active (s : Engine K) := 48 + match s with
  | .plan .. | .fill .. => 0
  | .choose _ _ xs _ _ => xs.length
  | .load _ xs R _ => xs.length+2*R.mem.used
  | .beginEdit D _ | .done D _ => 2*D.live.mem.used+2*D.shadow.mem.used
  | .run f u => f.held+(2*u.mem.used+5*u.stack.length+6)
  | .transfer R S _ _ _ _ => 2*R.mem.used+2*S.mem.used

/-- The concrete machine passes all word, control, access and space checks. -/
def Within (code : Layout) (n b : Nat) (s : Engine K) :=
  s.words code≤peak code n ∧ s.packed (limit b) ∧ s.control code (limit b) ∧
  s.guarded n (limit b) ∧ s.active≤arena n

/-- At least one first reply exists. Every such reply meets the time bound and
postcondition. All states from time zero through completion meet the checks. -/
def Execution (code : Layout) (n b : Nat) (s : Engine K) (budget : Nat)
    (post : Nat → Storage K → Prop) :=
  (∃ t D, Reply code s t D) ∧
    ∀ t D, Reply code s t D → t≤budget ∧
      (∀ i, i≤t → Within code n b (s.runFor code i)) ∧ post t D

/-- Observable reachable states. There is no invariant, time limit or
correctness hypothesis in either constructor. -/
inductive Reached (code : Layout) (n : Nat) : Storage K → List K → Prop where
  | start {w : List K} {D t} (hw : w.length≤n) (r : Reply code (.init n w) t D) :
      Reached code n D w
  | next {w : List K} {D E t} {e : Edit K} (h : Reached code n D w)
      (he : e.legal n w) (r : Reply code (.beginEdit D e) t E) :
      Reached code n E (e.apply w)

/-- Follow any finite adaptive policy. Its continuation receives both the
elapsed time and the entire returned storage before choosing the next edit. -/
def Play (code : Layout) (C n b : Nat) : {w : List K} → {h : Nat} →
    Storage K → Policy K n w h → Prop
  | _,_,_,.stop => True
  | w,_,D,.send e _ more =>
    Execution code n b (.beginEdit D e) (squareRoot C n b) fun t E =>
      Exact (e.apply w) E.report ∧ Play code C n b E (more t E)

/-- Theorem 1.1 for a fixed numeric comparison program. The first field of
one allocated pair is the answer. All bounds include the returned length. -/
structure Guarantee (K : Type) [LT K] [DecidableLT K] [LE K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [DecidableLE K] (code : Layout) (C n b : Nat) : Prop where
  scale : Scale n b
  root : b*b≤4*(n+1)
  bounds : limit b≤arena n ∧ arena n≤peak code n ∧ code.rom.size≤peak code n ∧
    peak code n≤nearLinear C n ∧ nearLinear C n<2^(logFactor C+3*logFactor n)
  preprocess : ∀ w : List K, w.length≤n →
    Execution code n b (.init n w) (nearLinear C n) fun _ D =>
      Reached code n D w ∧ Exact w D.report
  read : ∀ (D : Storage K) w, Reached code n D w →
    w.length≤n ∧ Exact w D.report ∧ (Engine.returned D).words code≤peak code n ∧
    ∃ i r, D.live.root=.ptr i ∧ i<D.live.mem.used ∧ i<D.live.mem.cells.size ∧
      D.live.mem.cells[i]?=some (.num D.report,r) ∧ D.report≤limit b
  edit : ∀ (D : Storage K) w, Reached code n D w → ∀ e : Edit K, e.legal n w →
    Execution code n b (.beginEdit D e) (squareRoot C n b) fun _ E =>
      Reached code n E (e.apply w) ∧ Exact (e.apply w) E.report
  histories : ∀ (w : List K), w.length≤n → ∀ (h : Nat) (p : Nat → Storage K → Policy K n w h),
    Execution code n b (.init n w) (nearLinear C n) fun t D =>
      Exact w D.report ∧ Play code C n b D (p t D)

/-- One layout and one constant work for all capacities. The block scale
is chosen before the ordered alphabet, input and adaptive requests. -/
theorem uniform_dynamic_lis :
    ∃ (code : Layout) (C : Nat), code.valid ∧ ∀ n : Nat, ∃ b : Nat, ∀ (K : Type)
      [LT K] [DecidableLT K] [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
      [DecidableLE K], Guarantee K code C n b := by
  sorry

end RAM
end Square
end DynamicLIS
