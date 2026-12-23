module

public import Two.Machine

@[expose] public section

namespace Two.RAM

open Machine

/-! A finite immutable store. Trie links and the extremal entries in a
branch are pointers. Values are never traversed when they are shared. -/

structure Entry (α : Type) where
  index : Int
  path : List Bool
  value : α

inductive Trie (α : Type) where
  | vacant
  | tip (e : Entry α)
  | node (l r : Trie α) (lo hi : Option (Entry α))

inductive Datum (α : Type) where
  | nil
  | num (z : Int)
  /-- An opaque symbol. It can only be compared. -/
  | sym (key : α)
  | pair (a b : Datum α)
  | dict (t : Trie (Datum α))

abbrev Value := Datum Nat

/-- Write the length in unary and then the remaining binary digits.
The second argument is read from low to high bits. -/
def digits : Nat → Nat → List Bool → List Bool
  | 0, _, tail => false :: tail
  | k+1, n, tail => true :: digits k (n/2) (decide (n%2 = 1) :: tail)

def block (n : Nat) := digits n.log2 n []

/-- A prefix-free order on signed keys. Complement all negative digits. -/
def key : Int → List Bool
  | .ofNat n => true :: block (n+1)
  | .negSucc n => false :: (block (n+1)).map Bool.not

namespace Trie

variable {α : Type}

def pick (a b : Option α) := match a with | none => b | some _ => a

def endAt (d : Bool) : Trie α → Option (Entry α)
  | .vacant => none
  | .tip e => some e
  | .node _ _ lo hi => if d then hi else lo

def join (l r : Trie α) : Trie α :=
  .node l r (pick (endAt false l) (endAt false r)) (pick (endAt true r) (endAt true l))

def child (d : Bool) : Trie α → Trie α
  | .node l r _ _ => if d then r else l
  | _ => .vacant

def here : Trie α → Option (Entry α)
  | .tip e => some e
  | _ => none

/-- The second component counts the nodes visited or built. -/
def read (t : Trie α) : List Bool → Option (Entry α) × Nat
  | [] => (t.here, 1)
  | b::p =>
    let u := read (t.child b) p
    (u.1, u.2+1)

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

/-- The test against the far bound reads at most one more bit than
that bound, even when the candidate lies far outside the range. -/
def ordered (d : Bool) : List Bool → List Bool → Bool × Nat
  | [], [] => (true, 1)
  | a::p, b::q =>
    if a = b then
      let u := ordered d p q
      (u.1, u.2+1)
    else (decide (a = d), 1)
  | _, _ => (false, 1)

end Trie

/-- In addition to the visits, allow eight units per bit for converting
each signed key to a path and for dispatch. -/
def get {α : Type} (t : Trie (Datum α)) (k : Int) : Datum α × Nat :=
  let u := t.read (key k)
  (match u.1 with | none => .nil | some e => e.value, 8 * bits k + u.2)

def set {α : Type} (t : Trie (Datum α)) (k : Int) (v : Datum α) : Datum α × Nat :=
  let p := key k
  let e := match v with | .nil => none | _ => some (Entry.mk k p v)
  let u := t.write e p
  (.dict u.1, 8 * bits k + u.2)

def seek {α : Type} (d : Bool) (t : Trie (Datum α)) (l r : Int) : Datum α × Nat :=
  let a := Trie.next d t (key (if d then r else l))
  let w := 8 * (bits l + bits r) + a.2
  match a.1 with
  | none => (.nil, w)
  | some e =>
    let b := Trie.ordered d e.path (key (if d then l else r))
    (if b.1 then .num e.index else .nil, w + b.2)

end Two.RAM
