module
public import Std

@[expose] public section

/-! # Breaking the two-thirds barrier for online dynamic planar distances

This specification depends only on Lean's standard library. A spherical map
encodes the fixed sparse input. An assignment changes one genuine length.
An answer is zero for infinity and one plus the exact distance otherwise.

The command interpreter below charges integer arithmetic, stack transitions,
input, output and collection. The final statement chooses one device before
the instance size and all requests. Service gives an inductive invariant,
and Guarantee bounds the actual calls and specifies their ordered replies.
Only the final theorem is a statement placeholder for Comparator.
-/

/-! Nonnegative integral lengths. A finite answer contains a walk witness
    and a lower bound over all walks, including ones with repeated edges. -/
namespace Planar

structure Graph (V E : Type) where
  tail : E → V
  head : E → V

variable {V E : Type} {G : Graph V E} {w w' : E → Nat}

inductive Walk (G : Graph V E) (w : E → Nat) : V → V → Nat → Prop
  | nil (s : V) : Walk G w s s 0
  | cons {t : V} {d : Nat} (e : E) (p : Walk G w (G.head e) t d) :
      Walk G w (G.tail e) t (w e + d)

def Exact (G : Graph V E) (w : E → Nat) (s t : V) : Option Nat → Prop
  | none => ∀ d, ¬ Walk G w s t d
  | some d => Walk G w s t d ∧ ∀ c, Walk G w s t c → d ≤ c

def set [DecidableEq E] (w : E → Nat) (e : E) (c : Nat) (f : E) : Nat :=
  if f = e then c else w f

end Planar

/-! Spherical map, initialization tape and answer format. -/
namespace Planar.Target

inductive Along {α : Type} (next : α → α) (x : α) : α → Prop
  | refl : Along next x x
  | more {y} : Along next x y → Along next x (next y)

abbrev Dart (h : Nat) := Fin h × Bool

def flip {h} (d : Dart h) : Dart h := (d.1, !d.2)

def code {h} (d : Dart h) : Nat := 2 * d.1.val + d.2.toNat

/-- The last k undirected edges are for connectivity of the map only.
    Each genuine arc is a separate ribbon, oriented from false to true. -/
structure Map (n m k : Nat) where
  atV : Dart (m+k) → Fin n
  rot : Dart (m+k) → Dart (m+k)

def spherical {n m k} (g : Map n m k) : Prop :=
  (∀ d, ∃ e, g.rot e = d) ∧
  (∀ x y, g.atV x = g.atV y ↔ Along g.rot x y) ∧
  (∀ v, ∃ d, g.atV d = v) ∧
  (∀ p : Fin n → Prop, (∀ d, p (g.atV d) → p (g.atV (flip d))) →
    ∀ x y, p x → p y) ∧
  ∃ F : Nat, n + F = m+k+2 ∧ ∃ face : Dart (m+k) → Fin F,
    (∀ i, ∃ d, face d = i) ∧
    (∀ x y, face x = face y ↔ Along (fun d => g.rot (flip d)) x y)

def graph {n m k} (g : Map n m k) : Graph (Fin n) (Fin m) where
  tail e := g.atV (Fin.castAdd k e, false)
  head e := g.atV (Fin.castAdd k e, true)

/-- Initialization input. Address 0,1,2 stores n,m,k, followed by five
    words per ribbon (two endpoints, two successors and the initial length). -/
def input {n m k} (g : Map n m k) (w : Fin m → Nat) (i : Nat) : Nat :=
  if i = 0 then n else if i = 1 then m else if i = 2 then k else
  let j := (i-3)/5
  if hj : j < m+k then
    let e : Fin (m+k) := ⟨j,hj⟩
    match (i-3)%5 with
    | 0 => (g.atV (e,false)).val
    | 1 => (g.atV (e,true)).val
    | 2 => code (g.rot (e,false))
    | 3 => code (g.rot (e,true))
    | _ => if h : j < m then w ⟨j,h⟩ else 0
  else 0

def encode : Option Nat → Nat
  | none => 0
  | some d => d+1

end Planar.Target

namespace Planar.Target
abbrev Weights (m : Nat) := Fin m → Nat
end Planar.Target

namespace Planar.SCPU

inductive Cell where
  | nil
  | atom (z : Int)
  | pair (a b : Cell)

namespace Cell

def bit (b : Bool) : Cell := if b then .atom 1 else .nil

def nat (x : Nat) : Cell := .atom x
def seq {V : Type} (f : V → Cell) : List V → Cell
  | [] => .nil
  | x::xs => .pair (f x) (seq f xs)

def bits (a : Int) := a.natAbs.log2 + 2
def weight : Cell → Nat
  | nil => 0
  | atom z => bits z
  | pair x y => 1 + x.weight + y.weight

end Cell

open Cell

inductive Calc where
  | add | sub | mul | div | rem | lt | eq | min | max

def Calc.out (a b : Int) : Calc → Cell
  | .add => .atom (a+b)
  | .sub => .atom (a-b)
  | .mul => .atom (a*b)
  | .div => .atom (a/b)
  | .rem => .atom (a%b)
  | .lt => bit (decide (a<b))
  | .eq => bit (decide (a=b))
  | .min => .atom (Min.min a b)
  | .max => .atom (Max.max a b)

inductive Op where
  | keep | left | right | null | empty | record
  | literal (z : Int)
  | math (b : Calc)

end Planar.SCPU

/- Uniform finite syntax. The only recursion is a tree traversal.
   'enter' returns a frame and zero, one, or two recursive arguments.
   'leave' receives that frame and the ordered list of answers. A
   one-child recursion also suffices for an unbounded while loop.
   Evaluation uses immutable references. Each constructor and each
   call frame costs at least one unit. Stack and allocation are bounded
   by total work even if there is no reclamation during a call. -/
namespace Planar.SCPU
open Cell

inductive Cmd where
  | op (p : Op)
  | seq (p q : Cmd)
  | both (p q : Cmd)
  | test (check yes no : Cmd)
  | walk (enter leave : Cmd)

end Planar.SCPU

namespace Planar.SCPU
open Planar.Target

variable {n m k W K P B U Q J : Nat}

/-- Exactly the finite part of Target.input. -/
def tape (g : Map n m k) (w : Weights m) :=
  Cell.seq (fun i => Cell.nat (input g w i)) (List.range (3+5*(m+k)))

structure Program where
  init : Cmd
  change : Cmd
  ask : Cmd

inductive Request (n m : Nat) where
  | edit (e : Fin m) (v : Nat)
  | ask (x y : Fin n)

def Valid (W : Nat) : Request n m → Prop
  | .edit _ v => v ≤ W
  | .ask .. => True

def edits : List (Request n m) → Nat
  | [] => 0
  | .ask ..::xs => edits xs
  | .edit ..::xs => 1+edits xs

def reply (g : Map n m k) (w : Weights m) :
    List (Request n m) → List (Option Nat) → Prop
  | [],rs => rs = []
  | .edit e v::xs,rs => reply g (set w e v) xs rs
  | .ask x y::xs,rs => ∃ d ds, rs = d::ds ∧ Exact (graph g) w x y d ∧ reply g w xs ds

end Planar.SCPU

namespace Planar.SCPU.Heap

/- Nodes, arrays and reference counting. -/
open Cell

inductive Tag where
  | free
  | link
  | zero
  | digit (neg odd : Bool)
deriving DecidableEq

structure Frame where
  tag : Tag
  l : Nat
  r : Nat
deriving DecidableEq

def blank : Frame := ⟨.free,0,0⟩

def up (z : Int) : Int := (z.natAbs / 2 : Nat)
def digit (z : Int) := Tag.digit (decide (z < 0)) (decide (z.natAbs % 2 = 1))

theorem up_lt {z} (h : z ≠ 0) : (up z).natAbs < z.natAbs := by
  exact Nat.div_lt_self (Int.natAbs_pos.mpr h) (Nat.lt_succ_self 1)

def consBit (neg odd : Bool) (z : Int) : Int :=
  let n := 2*z + (if odd then 1 else 0)
  if neg then -n else n

def hit (i j : Nat) : Nat := if j ≠ 0 ∧ i = j then 1 else 0
def Frame.out (f : Frame) (i : Nat) := hit f.l i + hit f.r i

/-- Physical arrays indexed by addresses, and a table indexed by a tag and
    two addresses. Zero addresses are permanently free. -/
structure Store where
  slot : Nat → Frame
  table : Frame → Nat
  refs : Nat → Nat
  unused : List Nat
  todo : List Nat
  root : Nat

def patch {A B : Type} [DecidableEq A] (f : A → B) (d : A) (x : B) := fun i => if i = d then x else f i

namespace Store
variable (s : Store)
def start (K : Nat) : Store :=
  ⟨fun _ => blank,fun _ => 0,fun _ => 0,(List.range K).map Nat.succ,[],0⟩

def install (d : Nat) (rest : List Nat) (a : Frame) : Store where
  slot := patch s.slot d a
  table := patch s.table a d
  refs i := s.refs i + a.out i
  unused := rest
  todo := d :: s.todo
  root := s.root

def make (a : Frame) : Store × Nat :=
  let old := s.table a
  if old = 0 then
    match s.unused with
    | [] => (s,0)
    | d::rest => (s.install d rest a,d)
  else (s,old)

def release (d : Nat) (rest : List Nat) : Store :=
  let a := s.slot d
  {s with
    slot := patch s.slot d blank
    table := patch s.table a 0
    refs := fun i => s.refs i - a.out i
    unused := d :: s.unused
    todo := a.l :: a.r :: rest}

def pop : Store :=
  match s.todo with
  | [] => s
  | d::ds =>
    if s.slot d ≠ blank ∧ s.refs d = 0 then s.release d ds else {s with todo := ds}

def assign (d : Nat) : Store :=
  {s with refs := fun j => s.refs j - hit s.root j + hit d j, todo := s.root :: s.todo, root := d}

end Store

def Store.link (s : Store) (i j : Nat) := s.make ⟨.link,i,j⟩

def Store.sweep (s : Store) : Nat → Store
  | 0 => s
  | k+1 => s.pop.sweep k

def Store.commit (s : Store) (i n : Nat) := (s.assign i).sweep (n+1)

/-- Logical functions in Store represent finite arrays. This predicate also
    bounds all words and both stacks. -/
structure Fits (K : Nat) (s : Store) : Prop where
  root : s.root ≤ K
  keys : ∀ i, (s.slot i).l ≤ K ∧ (s.slot i).r ≤ K
  slots : ∀ i, K < i → s.slot i = blank
  entries : ∀ a, s.table a ≤ K
  domain : ∀ a, s.table a ≠ 0 → a.l ≤ K ∧ a.r ≤ K
  votes : ∀ i, s.refs i ≤ 2*K+1
  ceiling : ∀ i, K < i → s.refs i = 0
  unused : s.unused.length ≤ K
  free : ∀ i ∈ s.unused, i ≤ K
  pending : s.todo.length ≤ K
  tasks : ∀ i ∈ s.todo, i ≤ K

/- Scalar and record operations. -/
def Store.number (s : Store) (z : Int) : Store × Nat :=
  if _h : z = 0 then s.make ⟨.zero,0,0⟩ else
    let a := s.number (up z)
    a.1.make ⟨digit z,a.2,0⟩
termination_by z.natAbs
decreasing_by exact up_lt _h

/-- Maximum depth K guards against cycles off the domain. On the domain
    even the last zero tag is reached. Count accesses along the digit path. -/
def Store.scan (s : Store) : Nat → Nat → Int × Nat
  | 0, _ => (0,0)
  | k+1, i =>
    match (s.slot i).tag with
    | .digit n o =>
      let t := s.scan k (s.slot i).l
      (consBit n o t.1,t.2+1)
    | _ => (0,1)

def Store.read (s : Store) (K i : Nat) := (s.scan K i).1

/-- Every access of make at key a lies within the arrays. There is a
    free address on a miss. -/
structure Can (K : Nat) (s : Store) (a : Frame) : Prop where
  pre : Fits K s
  left : a.l ≤ K
  right : a.r ≤ K
  reserve : s.unused ≠ []
  post : Fits K (s.make a).1
  out : (s.make a).2 ≤ K

/-- All make calls in number, in their order of execution. -/
def SafeNum (K : Nat) (s : Store) (z : Int) : Prop :=
  if _h : z = 0 then Can K s ⟨.zero,0,0⟩ else
    SafeNum K s (up z) ∧
      Can K (s.number (up z)).1 ⟨digit z,(s.number (up z)).2,0⟩
termination_by z.natAbs
decreasing_by exact up_lt _h

def Store.embed (s : Store) : Cell → Store × Nat
  | .nil => (s,0)
  | .atom z => s.number z
  | .pair x y =>
    let a := s.embed x
    let b := a.1.embed y
    b.1.link a.2 b.2

def SafeInput (K : Nat) (s : Store) : Cell → Prop
  | .nil => Fits K s
  | .atom z => SafeNum K s z
  | .pair x y =>
    let a := s.embed x
    let b := a.1.embed y
    SafeInput K s x ∧ SafeInput K a.1 y ∧ Can K b.1 ⟨.link,a.2,b.2⟩

def Store.input (s : Store) (x y : Nat) :=
  let a := s.embed (pair (nat x) (nat y))
  a.1.link s.root a.2

def io (x y : Nat) := 3*(2 + bits x + bits y)

def SafeArgs (K : Nat) (s : Store) (x y : Nat) :=
  let u := pair (nat x) (nat y)
  SafeInput K s u ∧ Can K (s.embed u).1 ⟨.link,s.root,(s.embed u).2⟩

namespace Store
variable (s : Store) (K i : Nat)
def record (i : Nat) := decide ((s.slot i).tag = .link)
def left (i : Nat) := if s.record i then (s.slot i).l else 0
def right (i : Nat) := if s.record i then (s.slot i).r else 0
def a := s.read K (s.left i)
def b := s.read K (s.right i)

/-- A primitive has at most one scalar result to intern. This does
    not materialize either subtree of a record. -/
def scalar : Op → Cell
  | .empty => bit (decide (i = 0))
  | .record => bit (s.record i)
  | .literal z => atom z
  | .math c => c.out (s.a K i) (s.b K i)
  | _ => nil

def act (f : Op) : Store × Nat :=
  match f with
  | .keep => (s,i)
  | .left => (s,s.left i)
  | .right => (s,s.right i)
  | _ => s.embed (s.scalar K i f)

def fee (f : Op) : Nat :=
  match f with
  | .literal z => 1 + bits z
  | .math _ => 1 + (bits (s.a K i) + bits (s.b K i) + (s.scalar K i f).weight)^2
  | _ => 1
end Store

def Readable (K : Nat) (s : Store) (i : Nat) :=
  i ≤ K ∧ (s.scan K i).2 ≤ bits (s.read K i)

structure SafeAct (K : Nat) (s : Store) (i : Nat) (f : Op) : Prop where
  pre : Fits K s
  addr : i ≤ K
  first : Readable K s (s.left i)
  second : Readable K s (s.right i)
  intern : SafeInput K s (s.scalar K i f)
  length : 3*(s.scalar K i f).weight ≤ 6*s.fee K i f

namespace Store
variable (s : Store)
def count (i : Nat) :=
  if s.right i = 0 then 0 else
  if s.right (s.right i) = 0 then 1 else 2

def frame (i : Nat) := s.left i
def first (i : Nat) := s.left (s.right i)
def second (i : Nat) := s.left (s.right (s.right i))

def single (f j : Nat) :=
  let a := s.link j 0
  a.1.link f a.2

def double (f j k : Nat) :=
  let a := s.single j k
  a.1.link f a.2
end Store

def SafeSingle (K : Nat) (s : Store) (f j : Nat) :=
  let a := s.link j 0
  Can K s ⟨.link,j,0⟩ ∧ Can K a.1 ⟨.link,f,a.2⟩

def SafeDouble (K : Nat) (s : Store) (f j k : Nat) :=
  let a := s.single j k
  SafeSingle K s j k ∧ Can K a.1 ⟨.link,f,a.2⟩

/-- Checked operational semantics on physical addresses. Fits, Can and Safe
    are safety assertions, never computed. Each premise takes the store
    returned by its predecessor. The program sees no logical cell names. -/
inductive Exec (K : Nat) : Cmd → Store → Nat → Store → Nat → Nat → Prop where
  | op (f : Op) {s : Store} {i} (ok : SafeAct K s i f)
      (ret : Fits K (s.act K i f).1) (bound : (s.act K i f).2 ≤ K) :
      Exec K (.op f) s i (s.act K i f).1 (s.act K i f).2 (s.fee K i f)
  | seq {p q s i t j u k m n}
      (a : Exec K p s i t j m) (b : Exec K q t j u k n) :
      Exec K (.seq p q) s i u k (m+n+1)
  | both {p q s i t j u k m n}
      (a : Exec K p s i t j m) (b : Exec K q t i u k n)
      (ok : Can K u ⟨.link,j,k⟩) :
      Exec K (.both p q) s i (u.link j k).1 (u.link j k).2 (m+n+1)
  | yes {p q r s i t j u k m n}
      (a : Exec K p s i t j m) (ne : j ≠ 0) (b : Exec K q t i u k n) :
      Exec K (.test p q r) s i u k (m+n+1)
  | no {p q r s i t j u k m n}
      (a : Exec K p s i t j m) (eq : j = 0) (b : Exec K r t i u k n) :
      Exec K (.test p q r) s i u k (m+n+1)
  | leaf {p q s i t j u k m n}
      (a : Exec K p s i t j m) (ec : t.count j = 0) (b : Exec K q t j u k n) :
      Exec K (.walk p q) s i u k (m+n+6)
  | one {p q s i t j u k v l m n h}
      (a : Exec K p s i t j m) (ec : t.count j = 1)
      (b : Exec K (.walk p q) t (t.first j) u k h)
      (ok : SafeSingle K u (t.frame j) k)
      (c : Exec K q (u.single (t.frame j) k).1 (u.single (t.frame j) k).2 v l n) :
      Exec K (.walk p q) s i v l (m+n+h+6)
  | two {p q s i t j u k v l w d m n h r}
      (a : Exec K p s i t j m) (ec : t.count j = 2)
      (b : Exec K (.walk p q) t (t.first j) u k h)
      (c : Exec K (.walk p q) u (t.second j) v l r)
      (ok : SafeDouble K v (t.frame j) k l)
      (e : Exec K q (v.double (t.frame j) k l).1 (v.double (t.frame j) k l).2 w d n) :
      Exec K (.walk p q) s i w d (m+n+h+r+6)

/-- A continuation saves command positions and at most two addresses, never
    a previous heap. -/
inductive Save
  | next (q : Cmd)
  | also (q : Cmd) (i : Nat)
  | pair (j : Nat)
  | check (q r : Cmd) (i : Nat)
  | enter (p q : Cmd)
  | one (q : Cmd) (f : Nat)
  | two (p q : Cmd) (f k : Nat)
  | merge (q : Cmd) (f j : Nat)

inductive State
  | run (s : Store) (i : Nat) (c : Cmd) (a : List Save)
  | ret (s : Store) (i : Nat) (a : List Save)

namespace State
def tick (K : Nat) : State → Option (State × Nat)
  | .run s i (.op f) a =>
    let r := s.act K i f
    some (.ret r.1 r.2 a,s.fee K i f)
  | .run s i (.seq p q) a => some (.run s i p (.next q::a),1)
  | .run s i (.both p q) a => some (.run s i p (.also q i::a),1)
  | .run s i (.test p q r) a => some (.run s i p (.check q r i::a),1)
  | .run s i (.walk p q) a => some (.run s i p (.enter p q::a),6)
  | .ret _ _ [] => none
  | .ret s i (.next q::a) => some (.run s i q a,1)
  | .ret s i (.also q j::a) => some (.run s j q (.pair i::a),1)
  | .ret s i (.pair j::a) =>
    let r := s.link j i
    some (.ret r.1 r.2 a,1)
  | .ret s i (.check q r j::a) => some (.run s j (if i = 0 then r else q) a,1)
  | .ret s i (.enter p q::a) =>
    if s.count i = 0 then some (.run s i q a,1) else
    if s.count i = 1 then some (.run s (s.first i) (.walk p q) (.one q (s.frame i)::a),1)
    else some (.run s (s.first i) (.walk p q) (.two p q (s.frame i) (s.second i)::a),1)
  | .ret s i (.one q f::a) =>
    let r := s.single f i
    some (.run r.1 r.2 q a,1)
  | .ret s i (.two p q f j::a) => some (.run s j (.walk p q) (.merge q f i::a),1)
  | .ret s i (.merge q f j::a) =>
    let r := s.double f j i
    some (.run r.1 r.2 q a,1)
end State

def Save.fits (K : Nat) : Save → Prop
  | .next _ | .enter .. => True
  | .also _ i | .pair i | .check _ _ i | .one _ i => i ≤ K
  | .two _ _ f j | .merge _ f j => f ≤ K ∧ j ≤ K

def Saved (K : Nat) (l : List Save) := ∀ z ∈ l, z.fits K

def Inside (K : Nat) : State → Prop
  | .run s i _ l | .ret s i l => Fits K s ∧ i ≤ K ∧ Saved K l ∧ l.length ≤ K

inductive Path (K : Nat) : State → State → Nat → Prop where
  | tick {a b n} (pre : Inside K a) (post : Inside K b) (st : a.tick K = some (b,n)) :
      Path K a b n
  | join {a b c n m} (first : Path K a b n) (second : Path K b c m) :
      Path K a c (n+m)

def Trace (K : Nat) (c : Cmd) (s : Store) (i : Nat) (t : Store) (j n : Nat) :=
  Path K (.run s i c []) (.ret t j []) n

/-- Tail recursion with one counter for fuel and one for the meter.
    The time used is the sum of transition costs, independent of fuel. -/
def State.eval (K : Nat) : Nat → State → Nat → Option (Store × Nat × Nat)
  | 0,_,_ => none
  | f+1,a,m =>
    match a.tick K with
    | some (b,t) => eval K f b (m+t)
    | none => match a with
      | .ret s j [] => some (s,j,m)
      | _ => none

def execute (K : Nat) (p : Cmd) (s : Store) (i : Nat) :=
  State.eval K (K+1) (.run s i p []) 0

/-- The only external data supplied to a command. -/
inductive Feed where
  | tape (x : Cell)
  | pair (x y : Nat)

namespace Feed
def load (s : Store) : Feed → Store × Nat
  | .tape x => s.embed x
  | .pair i j => s.input i j

def price : Feed → Nat
  | .tape x => 3*x.weight
  | .pair i j => io i j

def safe (K : Nat) (s : Store) : Feed → Prop
  | .tape x => SafeInput K s x
  | .pair i j => SafeArgs K s i j

end Feed

structure Receipt where
  heap : Store
  result : Int
  cost : Nat

/-- Reserve one root change plus enough pops for preparation and execution.
    An empty work stack makes the remaining pops no-ops. -/
def burn (f : Feed) (t : Nat) := f.price + 6*t

def bill (f : Feed) (t : Nat) (v : Int) :=
  (f.price + 1) + t + (burn f t + 1) + 1 + bits v

def publish (K : Nat) (f : Feed) (ask : Bool) (s : Store) (i t : Nat) : Receipt :=
  let v := if ask then s.read K i else 0
  ⟨s.commit (if ask then s.root else i) (burn f t),v,bill f t v⟩

/-- In particular there is no continuation, timing advice or credit as
    an argument to a subsequent call. -/
def call (K : Nat) (cmd : Cmd) (s : Store) (f : Feed) (ask : Bool) : Option Receipt :=
  let x := f.load s
  match execute K cmd x.1 x.2 with
  | none => none
  | some (t,j,c) => some (publish K f ask t j c)

/-- Physical safety for this call, including all steps and intermediate
    collector states. The assertions do not participate in execution. -/
structure SafeCall (K : Nat) (cmd : Cmd) (s : Store) (f : Feed) (ask : Bool) (r : Receipt) : Prop where
  start : Fits K s
  inputs : f.safe K s
  spent : r.cost ≤ K
  store : Fits K r.heap
  inner : ∃ t j m c, Exec K cmd (f.load s).1 (f.load s).2 t j m ∧
    Trace K cmd (f.load s).1 (f.load s).2 t j c ∧ m ≤ c ∧ c ≤ 3*m ∧ c ≤ K ∧
    (ask → Readable K t j) ∧ burn f c + 1 ≤ K ∧
    (∀ k, k ≤ burn f c + 1 → Fits K ((t.assign (if ask then t.root else j)).sweep k)) ∧
    publish K f ask t j c = r

def capacity (P : Nat) := 64*(P+1)

open Cell Target
variable {n m k D E W : Nat}

/-- Code occupies a fixed number of words, including literal bits. -/
def codeSize : Cmd → Nat
  | .op (.literal z) => 2 + bits z
  | .op _ => 2
  | .seq p q | .both p q | .walk p q => 3 + codeSize p + codeSize q
  | .test p q r => 4 + codeSize p + codeSize q + codeSize r

def codeWords (p : Program) := codeSize p.init + codeSize p.change + codeSize p.ask

/-- Seven tags, two child addresses. In addition to the directory
    reserve slots (3), counts (1), free and work stacks (2),
    continuation frames (5), root and registers, input and scalar
    scratch. All stacks here are temporary or bounded by capacity. -/
def arrays (K : Nat) :=
  7*(K+1)^2 + (3+1+2+5)*(K+1) + 64*(K+1)

structure Device where
  p : Program
  exponent : Nat

namespace Device
variable (v : Device)
def cap (n : Nat) := capacity ((n+2)^v.exponent)
def words (n : Nat) := arrays (v.cap n) + codeWords v.p + v.exponent + 1
def openCost (n : Nat) (r : Receipt) := v.words n + r.cost

def start (g : Map n m k) (w : Weights m) :=
  call (v.cap n) v.p.init (Store.start (v.cap n)) (.tape (tape g w)) false

def edit (n : Nat) (s : Store) (i x : Nat) :=
  call (v.cap n) v.p.change s (.pair i x) false

def ask (n : Nat) (s : Store) (x y : Nat) :=
  call (v.cap n) v.p.ask s (.pair x y) true

end Device

/-- The implementation invariant is private. Time already includes the
    complete request, all collection and query output. -/
structure Service (g : Map n m k) (w : Weights m) (v : Device)
    (W prep bank worst amort query : Nat) where
  inv : Weights m → Store → Nat → Prop
  space : v.words n ≤ prep
  fits : ∀ u s b, inv u s b → Fits (v.cap n) s
  start : ∃ r b, b ≤ bank ∧ v.openCost n r ≤ prep ∧
    SafeCall (v.cap n) v.p.init (Store.start (v.cap n)) (.tape (tape g w)) false r ∧
    inv w r.heap b
  edit : ∀ u s b, inv u s b → ∀ (e : Fin m) x, x ≤ W →
    ∃ r c, r.cost ≤ worst ∧ r.cost + c ≤ amort + b ∧
      SafeCall (v.cap n) v.p.change s (.pair e.val x) false r ∧
      inv (set u e x) r.heap c
  ask : ∀ u s b, inv u s b → ∀ x y : Fin n, ∃ r d, r.cost ≤ query ∧
    SafeCall (v.cap n) v.p.ask s (.pair x.val y.val) true r ∧
    r.result = (encode d : Int) ∧ Exact (graph g) u x y d ∧ inv u r.heap b

open Target

variable {n m k W P B J A Q : Nat} {v : Device} {s : Store} {g : Map n m k} {w : Weights m}

/-- An external observer for the online functions. Answer lists, accumulated
    costs and the request list are not part of the device state. -/
def replay (v : Device) (s : Store) : List (Request n m) →
    Option (Store × List Int × Nat × Nat)
  | [] => some (s,[],0,0)
  | .edit e x::l => do
    let r ← v.edit n s e.val x
    let (t,ds,b,q) ← replay v r.heap l
    pure (t,ds,r.cost+b,q)
  | .ask x y::l => do
    let r ← v.ask n s x.val y.val
    let (t,ds,b,q) ← replay v r.heap l
    pure (t,r.result::ds,b,r.cost+q)

variable {K i j : Nat} {s t : Store}

/- Finite encodings of the heap and the current continuation. -/
abbrev Addr (K : Nat) := Fin (K+1)

/-- Exactly K array cells and one length field. -/
structure Buffer (K : Nat) (X : Type) where
  len : Addr K
  arr : Fin K → X

def Buffer.contents {X Y : Type} (b : Buffer K X) (read : X → Y) :=
  List.ofFn (n:=b.len.val) (fun i => read (b.arr (i.castLE (Nat.le_of_lt_succ b.len.isLt))))

def Tag.encode : Tag → Fin 7
  | .free => 0
  | .link => 1
  | .zero => 2
  | .digit false false => 3
  | .digit false true => 4
  | .digit true false => 5
  | .digit true true => 6

def Tag.read (x : Fin 7) : Tag :=
  match x.val with
  | 0 => .free
  | 1 => .link
  | 2 => .zero
  | 3 => .digit false false
  | 4 => .digit false true
  | 5 => .digit true false
  | _ => .digit true true

structure Bank (K : Nat) where
  slot : Addr K → Fin 7 × Addr K × Addr K
  dir : Fin 7 → Addr K → Addr K → Addr K
  refs : Addr K → Fin (2*K+2)
  free : Buffer K (Addr K)
  todo : Buffer K (Addr K)
  root : Addr K

def Bank.unpack (b : Bank K) : Store where
  slot i := if h : i ≤ K then
    let a := b.slot ⟨i,Nat.lt_succ_of_le h⟩
    ⟨Tag.read a.1,a.2.1.val,a.2.2.val⟩
    else blank
  table a := if h : a.l ≤ K ∧ a.r ≤ K then
    (b.dir a.tag.encode ⟨a.l,Nat.lt_succ_of_le h.1⟩ ⟨a.r,Nat.lt_succ_of_le h.2⟩).val
    else 0
  refs i := if h : i ≤ K then (b.refs ⟨i,Nat.lt_succ_of_le h⟩).val else 0
  unused := b.free.contents Fin.val
  todo := b.todo.contents Fin.val
  root := b.root.val

/-- One entry per code position, including the root. -/
def book : Cmd → List Cmd
  | .op f => [.op f]
  | .seq p q => .seq p q :: (book p ++ book q)
  | .both p q => .both p q :: (book p ++ book q)
  | .walk p q => .walk p q :: (book p ++ book q)
  | .test p q r => .test p q r :: (book p ++ book q ++ book r)

variable {K : Nat} {p : Cmd} {z : Save} {l : List Save} {s : State}

abbrev PC (c : Cmd) := Fin (book c).length

/-- Five-word continuation record. -/
structure Line (K : Nat) (c : Cmd) where
  tag : Fin 8
  a : PC c
  b : PC c
  x : Addr K
  y : Addr K

def Line.unpack (r : Line K p) : Save :=
  let q := (book p).get r.a
  let t := (book p).get r.b
  match r.tag.val with
  | 0 => .next q
  | 1 => .also q r.x
  | 2 => .pair r.x
  | 3 => .check q t r.x
  | 4 => .enter q t
  | 5 => .one q r.x
  | 6 => .two q t r.x r.y
  | _ => .merge q r.x r.y

structure Image (K : Nat) (c : Cmd) where
  bank : Bank K
  i : Addr K
  pc : Option (PC c)
  stack : Buffer K (Line K c)

def Image.unpack (v : Image K p) : State :=
  let s := v.bank.unpack
  let a := v.stack.contents Line.unpack
  match v.pc with
  | none => .ret s v.i a
  | some pos => .run s v.i ((book p).get pos) a

variable {K i j n : Nat} {p : Cmd} {s t : State} {x y : Store}

def Store.scalarSpace (s : Store) (K i : Nat) (f : Op) :=
  match f with
  | .math _ => bits (s.a K i) + bits (s.b K i) + (s.scalar K i f).weight
  | _ => (s.scalar K i f).weight

def State.aux (K : Nat) : State → Nat
  | .run s i (.op f) _ => s.scalarSpace K i f
  | _ => 0

/-- The trace admits a finite representation at every step, including all
    continuations. Scalar operations have K+1 input and result bits in total
    available per step. -/
inductive Packed (K : Nat) (p : Cmd) : State → State → Nat → Prop where
  | tick (x y : Image K p) {n}
      (step : x.unpack.tick K = some (y.unpack,n)) (aux : x.unpack.aux K ≤ K+1) :
      Packed K p x.unpack y.unpack n
  | join {a b c u v} (x : Packed K p a b u) (y : Packed K p b c v) :
      Packed K p a c (u+v)

/-- Word counts by field, including the three stack lengths, the heap
    root and input pointer, and program counter with a halt position.
    Reserve two counters, a request buffer, scalar work buffers and scratch. -/
def bankWords (K : Nat) := 7*(K+1)^2 + 3*(K+1) + (K+1) + 2*(K+1) + 1
def imageWords (K : Nat) := bankWords K + 2 + (5*K + 1)
def working (K : Nat) := imageWords K + 2 + 8*(K+1) + 32*(K+1) + 16

variable {f : Feed} {a : Bool} {r : Receipt}

def FiniteCall (K : Nat) (p : Cmd) (x : Store) (f : Feed) (a : Bool) (r : Receipt) : Prop :=
  (∃ e : Bank K, e.unpack = x) ∧ (∃ e : Bank K, e.unpack = r.heap) ∧
  f.price ≤ K ∧ bits r.result ≤ K ∧ working K ≤ arrays K ∧ (book p).length ≤ codeSize p ∧
  ∃ y j n, Packed K p (.run (f.load x).1 (f.load x).2 p []) (.ret y j []) n ∧
    (∀ k, k ≤ burn f n + 1 →
      ∃ e : Bank K, e.unpack = (y.assign (if a then y.root else j)).sweep k) ∧
    publish K f a y j n = r

/-- A sufficient range for addresses, reference counts, control,
    phase counters, and original input indices and values. -/
def wordRange (P D E n : Nat) := 10*(P + D*n + n^E + n + 1)

open Target
variable {n m k P B J A Q W : Nat} {v : Device} {s : Store}
  {g : Map n m k} {w : Weights m} {p : Cmd} {f : Feed} {a : Bool} {r : Receipt}

/- Resource and correctness obligations. -/
def UsesSpace (v : Device) (n P : Nat) (p : Cmd) (s : Store) (f : Feed) (a : Bool) (r : Receipt) :=
  working (v.cap n) + codeSize p ≤ P ∧
  (book p).length ≤ P ∧ 2*v.cap n+2 ≤ P ∧ v.exponent ≤ P ∧
  SafeCall (v.cap n) p s f a r ∧ FiniteCall (v.cap n) p s f a r

/-- The per-request clock and peak guarantees on the actual outputs. -/
def Within (v : Device) (P J Q : Nat) (s : Store) : List (Request n m) → Prop
  | [] => ∃ b : Bank (v.cap n), b.unpack = s
  | .edit e x::xs => ∃ r, v.edit n s e.val x = some r ∧ r.cost ≤ J ∧
      UsesSpace v n P v.p.change s (.pair e.val x) false r ∧ Within v P J Q r.heap xs
  | .ask x y::xs => ∃ r, v.ask n s x.val y.val = some r ∧ r.cost ≤ Q ∧
      UsesSpace v n P v.p.ask s (.pair x.val y.val) true r ∧ Within v P J Q r.heap xs

/-- A single initial state for all possible continuations. The same state
    transition functions serve every request prefix, with no time horizon. -/
def Guarantee (g : Map n m k) (w : Weights m) (v : Device)
    (W P B J A Q : Nat) :=
  v.words n ≤ P ∧ ∃ r, v.start g w = some r ∧ v.openCost n r ≤ P ∧
    UsesSpace v n P v.p.init (Store.start (v.cap n)) (.tape (tape g w)) false r ∧
    ∀ xs : List (Request n m), (∀ x ∈ xs, SCPU.Valid W x) →
      Within v P J Q r.heap xs ∧
      ∃ t ds i j, replay v r.heap xs = some (t,ds.map (fun d => (encode d : Int)),i,j) ∧
        i ≤ B + A*edits xs ∧ j ≤ Q*(xs.length-edits xs) ∧ reply g w xs ds

/-- For all density and weight exponents, one online device has polynomial
startup and peak word space, logarithmic address width, worst-case query
exponent 15/23, and total assignment time bounded by the initial credit B
plus A per assignment, separately from startup. B has exponent 24/23,
A has exponent 15/23 and a single assignment has cap J of exponent 17/23.
All rates allow powers of the logarithm. -/
theorem online_distances :
    ∀ density degree : Nat, ∃ (v : Device) (b h width : Nat), ∀ n, 2 ≤ n →
      let F := (n.log2+2)^h
      ∃ P B J A Q : Nat, P ≤ n^b * F ∧ wordRange P density degree n < 2^(width*(n.log2+2)) ∧
        B^23 ≤ n^24 * F^23 ∧ J^23 ≤ n^17 * F^23 ∧
        A^23 ≤ n^15 * F^23 ∧ Q^23 ≤ n^15 * F^23 ∧
        ∀ m k, m ≤ density*n → k ≤ n → ∀ g : Map n m k, spherical g →
          ∀ w : Weights m, (∀ e, w e ≤ n^degree) →
            Nonempty (Service g w v (n^degree) P B J A Q) ∧
            Guarantee g w v (n^degree) P B J A Q := by
  sorry

end Planar.SCPU.Heap
