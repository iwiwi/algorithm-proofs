module

public import RangeLIS.Radix
public import RangeLIS.Source

@[expose] public section

/-!
Representing interned values and directories in separate banks.
-/

/-! Fixed-depth persistent binary tries. A path reads w low bits of
the key and then visits a leaf. Even a failed search follows every
level, with null children at an empty link. An update copies one cell
per level including the leaf. Subtrees are referenced by address. -/

namespace RangeLIS.RAM

inductive Trie (α : Type)
  | empty
  | value (a : α)
  | node (zero one : Trie α)

namespace Trie
variable {α : Type} {w i j k l : Nat} {a : α}

def child (t : Trie α) (i : Nat) : Trie α :=
  match t with
  | .node x y => if i = 0 then x else y
  | _ => .empty

def read : Nat → Trie α → Nat → Option α
  | 0, .value a, i => if i = 0 then some a else none
  | 0, _, _ => none
  | w+1, t, i => read w (t.child (i%2)) (i/2)

def write : Nat → Trie α → Nat → α → Trie α
  | 0, _, _, a => .value a
  | w+1, t, i, a =>
    let x := write w (t.child (i%2)) (i/2) a
    if i%2 = 0 then .node x (t.child 1) else .node (t.child 0) x

def row (w : Nat) (t : Trie (Trie α)) (i : Nat) := (read w t i).getD .empty

def read2 (w : Nat) (t : Trie (Trie α)) (i j : Nat) := read w (row w t i) j

def write2 (w : Nat) (t : Trie (Trie α)) (i j : Nat) (a : α) :=
  write w t i (write w (row w t i) j a)

@[simp] theorem read_empty (w i : Nat) : read (α := α) w .empty i = none := by
  induction w generalizing i with
  | zero => rfl
  | succ w ih => exact ih (i/2)

@[simp] theorem read2_empty (w i j : Nat) : read2 (α := α) w .empty i j = none := by
  simp [read2,row]

theorem read_write (t : Trie α) (i j : Nat) (a : α) (hi : i < 2^w) :
    read w (write w t i a) j = if i = j then some a else read w t j := by
  induction w generalizing t i j with
  | zero =>
    simp only [Nat.pow_zero] at hi
    have eq : i = 0 := by omega
    subst i
    by_cases h : j = 0 <;> cases t <;> simp [write,read,eq_comm,h]
  | succ w ih =>
    rw [Nat.pow_succ] at hi
    have r := ih (t.child (i%2)) (i/2) (j/2) (by omega)
    rw [write,read,read]
    by_cases x : i%2 = 0
    · rw [ite_eq_left x,child]
      by_cases y : j%2 = 0
      · rw [ite_eq_left y,r,y,x]
        have h : i/2 = j/2 ↔ i = j := by omega
        simp only [h]
      · have v : j%2 = 1 := by omega
        rw [ite_eq_right y,ite_eq_right (by omega : i ≠ j),v]
    · rw [ite_eq_right x,child]
      by_cases y : j%2 = 0
      · rw [ite_eq_left y,ite_eq_right (by omega : i ≠ j),y]
      · have v : j%2 = i%2 := by omega
        rw [ite_eq_right y,r,v]
        have h : i/2 = j/2 ↔ i = j := by omega
        simp only [h]

theorem read2_write2 (t : Trie (Trie α)) (i j k l : Nat) (a : α) (hi : i < 2^w) (hj : j < 2^w) :
    read2 w (write2 w t i j a) k l = if i = k ∧ j = l then some a else read2 w t k l := by
  unfold write2 read2
  by_cases same : i = k
  · subst k
    simp only [row,read_write _ _ _ _ hi,ite_true,Option.getD_some,true_and]
    exact read_write _ _ _ _ hj
  · simp only [row,read_write _ _ _ _ hi,same,ite_false,false_and]

end Trie
end RangeLIS.RAM

/-! Each record contains a pair of tagged handles. A record number
is stored under its two child keys. The second trie caches calls. -/

namespace RangeLIS.RAM
open Trie

inductive Handle
  | num (n : Nat)
  | ptr (i : Nat)

def Handle.key : Handle → Nat
  | .num n => 2*n
  | .ptr i => 2*i+1

def Handle.number : Handle → Nat
  | .num n => n
  | .ptr _ => 0

def Handle.tag : Handle → Nat
  | .num _ => 0
  | .ptr _ => 1

def Handle.Fits (cap size : Nat) : Handle → Prop
  | .num n => n ≤ cap
  | .ptr i => i < size

structure Cell where
  a : Handle
  b : Handle

def emptyCell : Cell := ⟨.num 0,.num 0⟩

structure Store where
  size : Nat
  cells : Trie Cell
  pairs : Trie (Trie Nat)
  memo : Trie (Trie Handle)

namespace Store

def init : Store := ⟨0,.empty,.empty,.empty⟩

def lookup (w : Nat) (s : Store) (i : Nat) : Cell := (read w s.cells i).getD emptyCell

def deref (w : Nat) (s : Store) : Handle → Cell
  | .num _ => emptyCell
  | .ptr i => lookup w s i

def index (w : Nat) (s : Store) (a b : Handle) := read2 w s.pairs a.key b.key

def extend (w : Nat) (s : Store) (a b : Handle) : Store :=
  ⟨s.size+1,write w s.cells s.size ⟨a,b⟩,write2 w s.pairs a.key b.key s.size,s.memo⟩

def intern (w : Nat) (s : Store) (a b : Handle) : Store × Handle :=
  match index w s a b with
  | some j => (s,.ptr j)
  | none => (extend w s a b,.ptr s.size)

def fetch (w : Nat) (s : Store) (id : Nat) (x : Handle) := read2 w s.memo id x.key

def save (w : Nat) (s : Store) (id : Nat) (x y : Handle) : Store :=
  {s with memo := write2 w s.memo id x.key y}

def primitive (w cap : Nat) (s : Store) (o : Op) (x : Handle) : Handle :=
  let v := deref w s x
  let a := v.a.number
  let b := v.b.number
  match o with
  | .id => x
  | .lit i => .num (min i cap)
  | .left => v.a
  | .right => v.b
  | .isPair => .num x.tag
  | .add => .num (min (a+b) cap)
  | .sub => .num (a-b)
  | .mul => .num (min (a*b) cap)
  | .div => .num (a/b)
  | .lt => .num (if a < b then 1 else 0)
  | .max => .num (Nat.max a b)
  | .eq => .num (if v.a.key = v.b.key then 1 else 0)

end Store

variable {a b : Handle} {cap n m w : Nat}

theorem Handle.key_eq (h : a.key = b.key) : a = b := by
  cases a <;> cases b <;> simp [key] at * <;> omega

theorem Handle.Fits.more (h : Handle.Fits cap n a) (le : n ≤ m) : Handle.Fits cap m a := by
  cases a with
  | num => exact h
  | ptr => exact Nat.lt_of_lt_of_le h le

def Room (w cap n : Nat) := 2*(cap+n+1) ≤ 2^w

theorem Room.more (h : Room w cap n) (small : m ≤ n) : Room w cap m := by
  unfold Room at *
  omega

theorem Handle.Fits.key_bound (h : Handle.Fits cap n a) (room : Room w cap n) : a.key < 2^w := by
  cases a <;> unfold Handle.Fits at h <;> unfold Room at room <;> simp [key] <;> omega

end RangeLIS.RAM

/-! The intern table and record array agree. Older records have only
backward links. -/

namespace RangeLIS.RAM
open Store Trie

deriving instance DecidableEq for Handle

structure Links (w cap : Nat) (s : Store) : Prop where
  fields : ∀ a b i, index w s a b = some i →
    i < s.size ∧ (lookup w s i).a = a ∧ (lookup w s i).b = b
  refs : ∀ i, i < s.size →
    Handle.Fits cap i (lookup w s i).a ∧ Handle.Fits cap i (lookup w s i).b

inductive Ref (w cap : Nat) (s : Store) : V → Handle → Prop
  | num {n} : n ≤ cap → Ref w cap s (.num n) (.num n)
  | pair {x y a b i} : Ref w cap s x a → Ref w cap s y b →
      index w s a b = some i → Ref w cap s (.pair x y) (.ptr i)

def Preserves (w cap : Nat) (s t : Store) :=
  ∀ x a, Ref w cap s x a → Ref w cap t x a

variable {w cap i j : Nat} {s t u : Store} {a b c d h : Handle} {x y z : V}

theorem Links.empty (w cap : Nat) : Links w cap init := by
  constructor <;> simp [index,init]

theorem Ref.fits (r : Ref w cap s x h) (v : Links w cap s) : Handle.Fits cap s.size h := by
  cases r with
  | num he => exact he
  | pair _ _ eq => exact (v.fields _ _ _ eq).1

theorem Ref.number (r : Ref w cap s x h) : h.number = x.read := by cases r <;> rfl

theorem Ref.unique (r : Ref w cap s x a) (q : Ref w cap s x b) : a = b := by
  induction r generalizing b with
  | num => cases q; rfl
  | pair _ _ e l r =>
    cases q with
    | pair ca cb f =>
      obtain rfl := l ca
      obtain rfl := r cb
      rw [e] at f
      rw [Option.some.inj f]

theorem Ref.decode (v : Links w cap s) (r : Ref w cap s x a) (q : Ref w cap s y a) : x = y := by
  induction r generalizing y with
  | num => cases q; rfl
  | pair _ _ e l r =>
    cases q with
    | pair ca cb f =>
      obtain ⟨_,x1,x2⟩ := v.fields _ _ _ e
      obtain ⟨_,y1,y2⟩ := v.fields _ _ _ f
      rw [←y1,x1] at ca
      rw [←y2,x2] at cb
      rw [l ca,r cb]

theorem Ref.deref (r : Ref w cap s x h) (v : Links w cap s) :
    Ref w cap s x.left (Store.deref w s h).a ∧ Ref w cap s x.right (Store.deref w s h).b := by
  cases r with
  | num => exact ⟨.num (Nat.zero_le _),.num (Nat.zero_le _)⟩
  | pair a b e =>
    obtain ⟨_,l,t⟩ := v.fields _ _ _ e
    rw [Store.deref,l,t]
    exact ⟨a,b⟩

theorem Preserves.refl (s : Store) : Preserves w cap s s := fun _ _ h => h
theorem Preserves.trans (p : Preserves w cap s t) (q : Preserves w cap t u) : Preserves w cap s u :=
  fun x a h => q _ _ (p x a h)

theorem Store.old (room : Room w cap s.size) (hi : i < s.size) :
    lookup w (extend w s a b) i = lookup w s i := by
  have h : s.size < 2^w := by unfold Room at room; omega
  rw [lookup,extend,read_write _ _ _ _ h,ite_eq_right (by omega)]
  rfl

theorem Store.new (room : Room w cap s.size) :
    lookup w (extend w s a b) s.size = ⟨a,b⟩ := by
  have h : s.size < 2^w := by unfold Room at room; omega
  simp only [lookup,extend,read_write _ _ _ _ h,ite_true,Option.getD_some]

theorem Store.index_extend (room : Room w cap s.size)
    (ha : Handle.Fits cap s.size a) (hb : Handle.Fits cap s.size b) :
    index w (extend w s a b) c d =
      if a = c ∧ b = d then some s.size else index w s c d := by
  have key : ∀ x y : Handle, x.key = y.key ↔ x = y := fun _ _ => ⟨Handle.key_eq,congrArg _⟩
  simp only [index,extend,read2_write2 _ _ _ _ _ _ (ha.key_bound room) (hb.key_bound room),key]

theorem Links.extend (v : Links w cap s) (room : Room w cap s.size)
    (ha : Handle.Fits cap s.size a) (hb : Handle.Fits cap s.size b) :
    Links w cap (Store.extend w s a b) := by
  constructor
  · intro c d i e
    rw [index_extend room ha hb] at e
    split at e
    · obtain ⟨rfl,rfl⟩ := ‹a = c ∧ b = d›
      obtain rfl := Option.some.inj e
      rw [Store.new room]
      exact ⟨Nat.lt_succ_self _,rfl,rfl⟩
    · obtain ⟨hi,l,r⟩ := v.fields _ _ _ e
      rw [old room hi]
      exact ⟨Nat.lt_succ_of_lt hi,l,r⟩
  · intro i hi
    rcases Nat.lt_or_eq_of_le (show i ≤ s.size from Nat.le_of_lt_succ hi) with lt|rfl
    · rw [old room lt]; exact v.refs i lt
    · rw [Store.new room]; exact ⟨ha,hb⟩

end RangeLIS.RAM

/-! Registers 0 and 1 address disjoint dictionaries for pairs and
completed calls. Registers 2 through 4 hold the cap, n and the input
handle. Records in bank a keep the two fields of each pair. -/

namespace RangeLIS.CPU

structure Radix where
  base : Nat
  depth : Nat

structure Format (w : Nat) (R : Radix) : Prop where
  base : 0 < R.base
  small : R.base < 2^w
  cover : 2^w ≤ R.base^R.depth
  short : R.depth ≤ w

structure Sized (w : Nat) (R : Radix) (h : Board) : Prop where
  fmt : Format w R
  base : h.base = R.base
  rounds : h.rounds = 2*R.depth
  fits : h.size < 2^w
  fresh : Fresh h

def directory (r : Reg) (body : Expr) :=
  Expr.bind (.get r) (.bind (.one .rounds (.val 0)) (.scope body .again))

def probe (r : Reg) :=
  Expr.bind (.val 0) (.bind (.slot 2) (.bind (.slot 2) (directory r observeBody)))

def record (r : Reg) := Expr.one (.put r) (directory r insertBody)

def shift (s : State) (r : Reg) (h : Board × Nat) := ({s with b := h.1} : State).set r h.2
def edited (d : Nat) (s : State) (r : Reg) (x y z : Nat) :=
  shift s r (insert s.b (2*d) (s.reg r) x y z)

def tick (d : Nat) := 128*(d+1)

variable {w x y z i j d : Nat} {r : Reg} {s : State} {f : Expr} {l : List Nat}
  {U : Region} {R : Radix} {h : Board}

theorem words (h : 4 ≤ w) : 2 < 2^w ∧ 2*w < 2^w := by
  induction h with
  | refl => decide
  | step _ ih => rw [Nat.pow_succ]; omega

theorem Sized.pos (u : Sized w R h) : 0 < h.base := by rw [u.base]; exact u.fmt.base

theorem Sized.digits (u : Sized w R h) (xw : x < 2^w) (yw : y < 2^w) :
    FitsDigits h.base (2*R.depth) x y := by
  rw [u.base]
  exact complete u.fmt.base u.fmt.cover xw yw

theorem Sized.roundFit (u : Sized w R h) (hp : 4 ≤ w) : 2*R.depth < 2^w := by
  have := (words hp).2
  have := u.fmt.short
  omega

theorem directory_call {n t : Nat} {u : State} {body : Expr} (geom : Sized w R s.b)
    (a : Pay w body body (2*R.depth::s.reg r::l) s n u t) (f : Expr) :
    Pay w f (directory r body) l s n u (t+8) := by
  have k : Pay w f (.one .rounds (.val 0)) (s.reg r::l) s (2*R.depth) s 2 :=
    (Pay.zero.one .rounds).out geom.rounds
  exact ((Pay.get r).bind (k.bind a.again.scope)).weaken (by omega)

theorem probe_run (hp : 4 ≤ w) (hx : x < 2^w) (hy : y < 2^w)
    (geom : Sized w R s.b) (tr : Tree s.b (2*R.depth) (s.reg r) U) (f : Expr) (l : List Nat) :
    Pay w f (probe r) (x::y::l) s (observe s.b (2*R.depth) (s.reg r) x y) s (tick R.depth) := by
  have a := observe_run (s := s) (words hp).1 (geom.roundFit hp) hx hy geom.pos geom.fits tr 0 (x::y::l)
  have b := directory_call (r := r) (l := x::y::0::x::y::l) geom a f
  have e := Pay.slot (w := w) (f := f) (s := s) (l := 0::x::y::l) 2
  have g := Pay.slot (w := w) (f := f) (s := s) (l := y::0::x::y::l) 2
  exact (Pay.zero.bind (e.bind (g.bind b))).weaken (by unfold tick depthCost; omega)

theorem record_run (hp : 4 ≤ w) (hx : x < 2^w) (hy : y < 2^w)
    (geom : Sized w R s.b) (t : Tree s.b (2*R.depth) (s.reg r) U) (inside : Inside U s.b.size)
    (space : s.b.size+(2*R.depth+1) < 2^w) (z : Nat) (f : Expr) (l : List Nat) :
    let u := edited R.depth s r x y z
    Pay w f (record r) (x::y::z::l) s (u.reg r) u (tick R.depth) := by
  have a := insert_run (s := s) (words hp).1 (geom.roundFit hp) hx hy t inside geom.fresh
    geom.pos (geom.digits hx hy) space z l
  have b := directory_call (r := r) (l := x::y::z::l) geom a f
  have e : (edited R.depth s r x y z).reg r = (insert s.b (2*R.depth) (s.reg r) x y z).2 :=
    by simp [edited,shift,State.set]
  exact ((b.one (.put r)).out e.symm).weaken (by unfold tick depthCost; omega)

open RAM

def pval (w : Nat) (S : Store) (x y : Nat) :=
  match Trie.read2 w S.pairs x y with
  | none => 0
  | some i => i+1

def mval (w : Nat) (S : Store) (x y : Nat) :=
  match Trie.read2 w S.memo x y with
  | none => 0
  | some h => h.key+1

def fields (w : Nat) (S : Store) (i : Nat) :=
  ((Store.lookup w S i).a.key,(Store.lookup w S i).b.key)

structure Contains (d : Nat) (s : State) (r : Reg) (value : Nat → Nat → Nat) (U : Region)
    (w : Nat) : Prop where
  inside : Inside U s.b.size
  tree : Tree s.b (2*d) (s.reg r) U
  read : ∀ x y, x < 2^w → y < 2^w → observe s.b (2*d) (s.reg r) x y = value x y

structure Image (w : Nat) (R : Radix) (S : Store) (s : State) : Prop where
  size : s.a.size = S.size
  nil : s.a.read 0 = (0,0)
  data : ∀ i, i < S.size → s.a.read (i+1) = fields w S i
  geom : Sized w R s.b
  both : ∃ U V, Apart U V ∧ Contains R.depth s .r0 (pval w S) U w ∧
    Contains R.depth s .r1 (mval w S) V w

def initialized (R : Radix) (tape : List Nat) :=
  {start tape with b := Board.empty.setup R.base (2*R.depth)}

theorem image_start (fmt : Format w R) (tape : List Nat) :
    Image w R Store.init (initialized R tape) := by
  have size : Sized w R (initialized R tape).b :=
    ⟨fmt,by simp [initialized,Board.setup,Board.empty,Pool.empty],rfl,
      Nat.pow_pos (by decide),fun _ _ _ => rfl⟩
  refine ⟨rfl,rfl,by intro i hi; exact False.elim (Nat.not_lt_zero _ hi),size,emptyRegion,
    emptyRegion,by intro i e; contradiction,
    ⟨by intro i e; contradiction,.zero ..,?_⟩,⟨by intro i e; contradiction,.zero ..,?_⟩⟩
  all_goals
    intro x y _ _
    have h : (initialized R tape).b.toPool.read 0 = (0,0) := rfl
    simp [show (initialized R tape).reg .r0 = 0 from rfl,
      show (initialized R tape).reg .r1 = 0 from rfl,observe_zero _ h,pval,mval,Store.init]

end RangeLIS.CPU

namespace RangeLIS.CPU

variable {w x y z d : Nat} {s t : State} {r r' : Reg} {U V : Region} {R : Radix}
  {F G H : Nat → Nat → Nat}

theorem Contains.move (v : Contains d s r F U w) (b : t.b=s.b) (e : t.reg r=s.reg r) :
    Contains d t r F U w :=
  ⟨by rw [b]; exact v.inside, by rw [b,e]; exact v.tree,
    fun x y hx hy => by rw [b,e]; exact v.read _ _ hx hy⟩

theorem Contains.put (a : Contains R.depth s r F U w) (b : Contains R.depth s r' G V w)
    (geom : Sized w R s.b) (apart : Apart U V) (ne : r ≠ r')
    (hx : x < 2^w) (hy : y < 2^w) (room : s.b.size+(2*R.depth+1) < 2^w)
    (spec : ∀ i j, H i j = if x=i ∧ y=j then z else F i j) :
    let t := edited R.depth s r x y z
    Sized w R t.b ∧ ∃ W, Apart W V ∧ Contains R.depth t r H W w ∧ Contains R.depth t r' G V w := by
  let k := insert s.b (2*R.depth) (s.reg r) x y z
  let W := IncludeNew U s.b.size k.1.size
  let t := edited R.depth s r x y z
  have change := written a.tree a.inside geom.fresh geom.pos (geom.digits hx hy) z
  have step : Edit s.b k.1 U := change.edits
  have size : k.1.size ≤ s.b.size+(2*R.depth+1) := change.bound
  have reg : t.reg r = k.2 := by simp [t,edited,shift,State.set,k]
  have reg' : t.reg r' = s.reg r' := by simp [t,edited,shift,State.set,Ne.symm ne]
  have old := b.tree.up step apart.flip
  have ext := step.old.1
  refine ⟨⟨geom.fmt,step.base.trans geom.base,step.rounds.trans geom.rounds,
    Nat.lt_of_le_of_lt size room,change.free⟩,W,?_,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · intro i hi vi
    rcases hi with hi|hi
    · exact apart _ hi vi
    · have := b.inside _ vi; omega
  · intro i hi
    rcases hi with hi|hi
    · exact Nat.le_trans (a.inside _ hi) ext
    · exact hi.2
  · rw [reg]; exact change.good
  · intro i j lo hi
    rw [reg,spec,←a.read i j lo hi]
    exact change.read _ _ (geom.digits lo hi)
  · intro i hi; exact Nat.le_trans (b.inside _ hi) ext
  · rw [reg']; exact old.1
  · intro i j lo hi
    rw [reg']
    exact (old.2 i j).trans (b.read i j lo hi)

end RangeLIS.CPU

/-! A fresh pair occupies one record in bank a. Its address goes into
the pair index. The retained handle and both I/O streams are separate
from the two directories. -/

namespace RangeLIS.CPU
open RAM RAM.Store

def extra (s : State) :=
  (s.reg .r2,s.reg .r3,s.reg .r4,s.tape,s.out)

def expand (w : Nat) (s : State) (x y : Nat) :=
  edited w {s with a := s.a.push x y} .r0 x y (s.a.size+1)

variable {w cap i j : Nat} {R : Radix} {S T : Store} {s t : State} {a b : Handle}

theorem Image.move (v : Image w R S s) (a : t.a = s.a) (b : t.b = s.b)
    (left : t.reg .r0 = s.reg .r0) (right : t.reg .r1 = s.reg .r1) : Image w R S t := by
  refine ⟨a ▸ v.size,?_,?_,by rw [b]; exact v.geom,?_⟩
  · rw [a,v.nil]
  · intro i hi; rw [a,v.data _ hi]
  · obtain ⟨U,V,D,F,G⟩ := v.both
    exact ⟨U,V,D,F.move b left,G.move b right⟩

theorem Image.extend (v : Image w R S s) (room : Room w cap S.size)
    (ha : Handle.Fits cap S.size a) (hb : Handle.Fits cap S.size b)
    (space : s.b.size+(2*R.depth+1) < 2^w) :
    Image w R (Store.extend w S a b) (expand R.depth s a.key b.key) := by
  have xa := ha.key_bound room
  have xb := hb.key_bound room
  have sz := v.size
  let t := {s with a := s.a.push a.key b.key}
  obtain ⟨U,V,D,F,G⟩ := v.both
  have g := F.move (t := t) rfl rfl
  have m := G.move (t := t) rfl rfl
  have ch : ∀ i j, pval w (Store.extend w S a b) i j =
      if a.key = i ∧ b.key = j then s.a.size+1 else pval w S i j := by
    intro i j
    simp only [pval,Store.extend,Trie.read2_write2 _ _ _ _ _ _ xa xb,sz]
    by_cases e : a.key = i ∧ b.key = j <;> simp [e]
  obtain ⟨ok,W,dis,pair,memo⟩ := g.put m v.geom D (by decide) xa xb space ch
  refine ⟨congrArg Nat.succ sz,?_,?_,ok,W,V,dis,pair,memo⟩
  · exact ((s.a.grow a.key b.key).2 0 (Nat.zero_le _)).trans v.nil
  · intro i hi
    change i < S.size+1 at hi
    change (s.a.push a.key b.key).read (i+1) = fields w (Store.extend w S a b) i
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with small|eq
    · rw [(s.a.grow a.key b.key).2 _ (by omega),v.data i small]
      simp only [fields,Store.old room small]
    · rw [eq,fields,Store.new room,←sz]
      exact Pool.latest ..

theorem Image.save (v : Image w R S s) (hi : i < 2^w) (ha : a.key < 2^w) (b : Handle) (space : s.b.size+(2*R.depth+1) < 2^w) :
    Image w R (Store.save w S i a b) (edited R.depth s .r1 i a.key (b.key+1)) := by
  have ch : ∀ x y, mval w (Store.save w S i a b) x y =
      if i = x ∧ a.key = y then b.key+1 else mval w S x y := by
    intro x y
    simp only [mval,Store.save,Trie.read2_write2 _ _ _ _ _ _ hi ha]
    by_cases e : i = x ∧ a.key = y <;> simp [e]
  obtain ⟨U,V,D,F,G⟩ := v.both
  obtain ⟨ok,W,dis,memo,pair⟩ := G.put F v.geom D.flip (by decide) hi ha space ch
  exact ⟨v.size,v.nil,v.data,ok,U,W,dis.flip,pair,memo⟩

theorem pval_index (w : Nat) (S : Store) (a b : Handle) :
    pval w S a.key b.key = match index w S a b with
    | none => 0
    | some i => i+1 := rfl

theorem mval_fetch (w : Nat) (S : Store) (i : Nat) (a : Handle) :
    mval w S i a.key = match fetch w S i a with
    | none => 0
    | some b => b.key+1 := rfl

theorem key_fit (ha : Handle.Fits cap S.size a) (room : Room w cap S.size) :
    a.key + 1 < 2^w := by
  cases a <;> unfold Handle.Fits at ha <;> unfold Room at room <;> simp [Handle.key] <;> omega

end RangeLIS.CPU

/-! Pair interning. Decode a nonzero record address j+1 as a tagged
handle 2j+1. On a miss allocate precisely one record. -/

namespace RangeLIS.CPU
open RAM RAM.Store Expr

def pointer (i : Nat) := two .sub (two .mul (slot i) (val 2)) (val 1)

def addRecord :=
  bind (two (.alloc .a) (slot 1) (slot 2)) (bind (slot 3) (bind (slot 3)
    (bind (record .r0) (pointer 3))))

def pairCode := bind (probe .r0) (test (slot 0) (pointer 0) addRecord)

variable {w cap i j x y : Nat} {R : Radix} {S T : Store} {s t : State} {a b u : Handle}
  {l : List Nat} {f : Expr}

theorem pointer_run (hp : 4 ≤ w) (fit : 2*(j+1) < 2^w) (eq : l[i]?.getD 0 = j+1)
    (s : State) (f : Expr) : Pay w f (pointer i) l s (Handle.ptr j).key s 5 := by
  have h := (words hp).1
  have start : Pay w f (.two .mul (.slot i) (.val 2)) l s ((j+1)*2) s 3 :=
    ((Pay.slot i).out eq).two (.val h) .mul (show (j+1)*2 < 2^w by omega)
  exact (start.two (.val (by omega : 1 < 2^w)) .sub
    (show (j+1)*2-1 < 2^w by omega)).out (show (j+1)*2-1 = 2*j+1 by omega)

theorem add_record (hp : 4 ≤ w) (fit : 2*(s.a.size+1) < 2^w) (hx : x < 2^w) (hy : y < 2^w)
    (geom : Sized w R s.b) {U : Region}
    (hot : Tree s.b (2*R.depth) (s.reg .r0) U) (inside : Inside U s.b.size) (space : s.b.size+(2*R.depth+1) < 2^w)
    (l : List Nat) (f : Expr) :
    Pay w f addRecord (0::x::y::l) s (Handle.ptr s.a.size).key (expand R.depth s x y) (tick R.depth+14) := by
  let t := {s with a := s.a.push x y}
  let l₁ := (s.a.size+1)::0::x::y::l
  let l₂ := y::l₁
  let l₃ := x::l₂
  let k := expand R.depth s x y
  have a : Pay w f (.two (.alloc .a) (slot 1) (slot 2)) (0::x::y::l) s (s.a.size+1) t 3 :=
    (Pay.slot 1).two (.slot 2) (.alloc .a) (show s.a.size+1 < 2^w by omega)
  have b := Pay.slot (l := l₁) (s := t) (w := w) (f := f) 3
  have c := Pay.slot (l := l₂) (s := t) (w := w) (f := f) 3
  have h := record_run (s := t) (r := .r0) hp hx hy geom hot inside space (s.a.size+1) f (0::x::y::l)
  have p := pointer_run (l := k.reg .r0::l₃) (i := 3) hp fit rfl k f
  exact (a.bind (b.bind (c.bind (h.bind p)))).weaken (by omega)

theorem pair_run (hp : 4 ≤ w) (v : Image w R S s) (active : Links w cap S)
    (room : Room w cap (S.size+1)) (ha : Handle.Fits cap S.size a) (hb : Handle.Fits cap S.size b)
    (space : s.b.size+(2*R.depth+1) < 2^w) (res : intern w S a b = (T,u))
    (l : List Nat) (f : Expr) :
    ∃ t, Image w R T t ∧ extra t = extra s ∧
      Pay w f pairCode (a.key::b.key::l) s u.key t (3*tick R.depth) := by
  have small := room.more (Nat.le_succ _)
  have x := ha.key_bound small
  have y := hb.key_bound small
  obtain ⟨U,V,_,pair,_⟩ := v.both
  have look := probe_run hp x y v.geom pair.tree f l
  rw [pair.read _ _ x y,pval_index] at look
  have fits : 2*(S.size+1) < 2^w := by unfold Room at room; omega
  unfold intern at res
  cases h : index w S a b with
  | some j =>
    rw [h] at look res
    cases res
    have lt := (active.fields _ _ _ h).1
    have p := pointer_run (l := (j+1)::a.key::b.key::l) (i := 0) (j := j)
      hp (by omega) rfl s f
    refine ⟨s,v,rfl,Pay.weaken (look.bind (j := 7) ?_) ?_⟩
    · exact (Pay.slot (l := (j+1)::a.key::b.key::l) 0).yes (Nat.succ_ne_zero j) p
    · unfold tick; omega
  | none =>
    rw [h] at look res
    cases res
    have q := add_record (s := s) hp (by rw [v.size]; exact fits) x y v.geom pair.tree pair.inside space l f
    have tag := q.out (congrArg (fun j => (Handle.ptr j).key) v.size)
    refine ⟨_,v.extend small ha hb space,rfl,Pay.weaken (look.bind (j := tick R.depth+16) ?_) ?_⟩
    · exact Pay.weaken ((Pay.slot (l := 0::a.key::b.key::l) 0).no tag) (by omega)
    · unfold tick; omega

end RangeLIS.CPU

/-! Tagged word access and projections. A number is even and a record
is odd. Reading either child of a number returns the zero word. -/

namespace RangeLIS.CPU
open RAM RAM.Store Expr

def halfAt (i : Nat) := two .div (slot i) (val 2)
def address (i : Nat) := test (oddAt i) (two .add (halfAt i) (val 1)) (val 0)
def number (i : Nat) := test (oddAt i) (val 0) (halfAt i)
def leftAt (i : Nat) := one (.left .a) (address i)
def rightAt (i : Nat) := one (.right .a) (address i)
def numeric (p : Expr) := two .mul (val 2) p

variable {R : Radix} {w cap i j v : Nat} {S : Store} {s : State} {a b : Handle}
  {l : List Nat} {f p : Expr}

theorem half_run (hp : 4 ≤ w) (hx : v < 2^w) (eq : l[i]?.getD 0 = v) (s : State) (f : Expr) :
    Pay w f (halfAt i) l s (v/2) s 3 :=
  ((Pay.slot i).out eq).two (.val (words hp).1) .div (show v/2 < 2^w by omega)

theorem tag_run (hp : 4 ≤ w) (eq : l[i]?.getD 0 = a.key) (s : State) (f : Expr) :
    Pay w f (oddAt i) l s a.tag s 3 := by
  apply (odd_at (words hp).1 eq f s).out
  cases a <;> simp [Handle.tag,Handle.key] <;> omega

theorem number_run (hp : 4 ≤ w) (ha : a.key < 2^w) (eq : l[i]?.getD 0 = a.key) (s : State)
    (f : Expr) : Pay w f (number i) l s a.number s 7 := by
  cases a with
  | num n =>
    have zero := tag_run hp eq s f
    have half := half_run hp ha eq s f
    exact zero.no (half.out (show 2*n/2 = n by omega))
  | ptr n => exact (tag_run hp eq s f).yes (Nat.succ_ne_zero 0) (Pay.zero.weaken (by decide : 1 ≤ 3))

def addr : Handle → Nat
  | .num _ => 0
  | .ptr i => i+1

theorem address_run (hp : 4 ≤ w) (ha : a.key < 2^w) (eq : l[i]?.getD 0 = a.key) (s : State)
    (f : Expr) : Pay w f (address i) l s (addr a) s 9 := by
  cases a with
  | num n => exact (tag_run hp eq s f).no (Pay.zero.weaken (by decide : 1 ≤ 5))
  | ptr n =>
    have half := half_run hp ha eq s f
    change 2*n+1 < 2^w at ha
    have u := half.out (show (2*n+1)/2 = n by omega)
    exact (tag_run hp eq s f).yes (Nat.succ_ne_zero 0)
      (u.two (.val (by omega : 1 < 2^w)) .add (show n+1 < 2^w by omega))

theorem Image.deref (v : Image w R S s) (ha : Handle.Fits cap S.size a) :
    s.a.read (addr a) = ((Store.deref w S a).a.key,(Store.deref w S a).b.key) := by
  cases a with
  | num => exact v.nil
  | ptr => exact v.data _ ha

theorem fields_run (hp : 4 ≤ w) (v : Image w R S s)
    (room : Room w cap S.size) (ha : Handle.Fits cap S.size a)
    (eq : l[i]?.getD 0 = a.key) (f : Expr) :
    Pay w f (leftAt i) l s (deref w S a).a.key s 10 ∧
      Pay w f (rightAt i) l s (deref w S a).b.key s 10 := by
  have e := address_run hp (ha.key_bound room) eq s f
  exact ⟨(e.one (.left .a)).out (congrArg Prod.fst (v.deref ha)),
    (e.one (.right .a)).out (congrArg Prod.snd (v.deref ha))⟩

theorem Pay.numeric (v : Pay w f p l s i s j) (hp : 4 ≤ w) (fit : 2*i < 2^w) :
    Pay w f (CPU.numeric p) l s (Handle.num i).key s (1+j+1) :=
  (Pay.val (words hp).1).two v .mul fit

theorem child_fits (links : Links w cap S) (fit : Handle.Fits cap S.size a) :
    Handle.Fits cap S.size (deref w S a).a ∧ Handle.Fits cap S.size (deref w S a).b := by
  cases a with
  | num => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | ptr i =>
    obtain ⟨q,r⟩ := links.refs i fit
    exact ⟨q.more (Nat.le_of_lt fit),r.more (Nat.le_of_lt fit)⟩

theorem number_bound {n : Nat} (h : Handle.Fits cap n a) : a.number ≤ cap := by
  cases a with
  | num => exact h
  | ptr => exact Nat.zero_le _

end RangeLIS.CPU

/-! Implementation of each source operation. Account for the full
product before the arithmetic cap and for the tag in every result. -/

namespace RangeLIS.CPU
open RAM RAM.Store Expr

def capped (p : Expr) := two .min p (get .r2)

def viaPair (p : Expr) := bind (leftAt 0) (bind (rightAt 1) (numeric p))
def operation (o : Binary) := two o (number 1) (number 0)

def primitiveCode : Op → Expr
  | .id => slot 0
  | .lit i => numeric (capped (val i))
  | .left => leftAt 0
  | .right => rightAt 0
  | .isPair => numeric (oddAt 0)
  | .add => viaPair (capped (operation .add))
  | .sub => viaPair (operation .sub)
  | .mul => viaPair (capped (operation .mul))
  | .div => viaPair (operation .div)
  | .lt => viaPair (operation .lt)
  | .max => viaPair (operation .max)
  | .eq => viaPair (two .eq (slot 1) (slot 0))

def litBound (w : Nat) : Op → Prop
  | .lit i => i < 2^w
  | _ => True

variable {R : Radix} {w cap i j n : Nat} {S : Store} {s : State} {a b : Handle}
  {l : List Nat} {f p : Expr}

theorem Pay.capAt (v : Pay w f p l s i s j) (eq : s.reg .r2 = cap) (fit : cap < 2^w) :
    Pay w f (capped p) l s (min i cap) s (j+1+1) :=
  v.two ((Pay.get .r2).out eq) .min (show min i cap < 2^w by omega)

theorem primitive_run (hp : 4 ≤ w) (v : Image w R S s) (active : Links w cap S)
    (room : Room w cap S.size) (ha : Handle.Fits cap S.size a)
    (eq : s.reg .r2 = cap) (prod : cap*cap < 2^w) (o : Op) (fit : litBound w o)
    (f : Expr) (l : List Nat) :
    Pay w f (primitiveCode o) (a.key::l) s (primitive w cap S o a).key s 50 := by
  let x := (deref w S a).a
  let y := (deref w S a).b
  let stack := y.key::x.key::a.key::l
  obtain ⟨u,t⟩ := child_fits active ha
  have b : x.number ≤ cap := number_bound u
  have c : y.number ≤ cap := number_bound t
  have upper : 2*cap < 2^w := by unfold Room at room; omega
  have low := (words hp).1
  have ac : cap < 2^w := by omega
  have a₁ := number_run (l := stack) (i := 1) hp (u.key_bound room) rfl s f
  have b₁ := number_run (l := stack) (i := 0) hp (t.key_bound room) rfl s f
  have h := fields_run (l := a.key::l) (i := 0) hp v room ha rfl f
  have h' := fields_run (l := x.key::a.key::l) (i := 1) hp v room ha rfl f
  have both : ∀ {p i}, Pay w f p stack s i s 17 → 2*i < 2^w →
      Pay w f (viaPair p) (a.key::l) s (Handle.num i).key s 50 := by
    intro p i k e
    exact (h.1.bind (h'.2.bind (k.numeric hp e))).weaken (by decide)
  cases o with
  | id => exact (Pay.slot 0).weaken (by decide)
  | left => exact h.1.weaken (by decide)
  | right => exact h.2.weaken (by decide)
  | lit i =>
    have e := (Pay.val (l := a.key::l) (f := f) (s := s) (x := i) fit).capAt eq ac
    exact (e.numeric hp (by omega)).weaken (by decide)
  | isPair =>
    have a₀ := tag_run (l := a.key::l) (i := 0) (a := a) hp rfl s f
    have t : a.tag ≤ 1 := by cases a <;> simp [Handle.tag]
    exact (a₀.numeric hp (by omega)).weaken (by decide)
  | add =>
    have t : Pay w f (operation .add) stack s (x.number+y.number) s 15 :=
      a₁.two b₁ .add (show x.number+y.number < 2^w by omega)
    exact both (t.capAt eq ac) (by omega)
  | mul =>
    have t : Pay w f (operation .mul) stack s (x.number*y.number) s 15 :=
      a₁.two b₁ .mul (Nat.lt_of_le_of_lt (Nat.mul_le_mul b c) prod)
    exact both (t.capAt eq ac) (by omega)
  | sub =>
    have t : Pay w f (operation .sub) stack s (x.number-y.number) s 15 :=
      a₁.two b₁ .sub (show x.number-y.number < 2^w by omega)
    exact both (i := x.number-y.number) (t.weaken (by decide)) (by omega)
  | div =>
    have le := Nat.div_le_self x.number y.number
    have t : Pay w f (operation .div) stack s (x.number/y.number) s 15 :=
      a₁.two b₁ .div (show x.number/y.number < 2^w by omega)
    exact both (i := x.number/y.number) (t.weaken (by decide)) (by omega)
  | max =>
    have t : Pay w f (operation .max) stack s (max x.number y.number) s 15 :=
      a₁.two b₁ .max (show max x.number y.number < 2^w by omega)
    exact both (i := max x.number y.number) (t.weaken (by decide)) (by omega)
  | lt =>
    have t : Pay w f (operation .lt) stack s (if x.number < y.number then 1 else 0) s 15 :=
      a₁.two b₁ .lt (show (if x.number < y.number then 1 else 0) < 2^w by split <;> omega)
    exact both (t.weaken (by decide)) (by split <;> omega)
  | eq =>
    have t : Pay w f (two .eq (slot 1) (slot 0)) stack s (if x.key = y.key then 1 else 0) s 3 :=
      (Pay.slot 1).two (Pay.slot 0) .eq (show (if x.key = y.key then 1 else 0) < 2^w by split <;> omega)
    exact both (t.weaken (by decide)) (by split <;> omega)

end RangeLIS.CPU
