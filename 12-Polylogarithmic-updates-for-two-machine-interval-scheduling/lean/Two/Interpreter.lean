module
public import Two.Execution

@[expose] public section
namespace Two.RAM

open Machine Datum

variable {α : Type} [LE α] [DecidableLE α]

/-! A depth-limited interpreter for inspecting the compiled program. The
depth is a guard on the host-language recursion, independent of all
numeric arguments. Every terminating derivation replays with its exact
charges once the guard is large enough. -/


def dispatch (width : Nat) (go : Code → Datum α → Option (Datum α × Nat)) : Code → Datum α → Option (Datum α × Nat)
  | .copy, a => some (a,1)
  | .nil, _ => some (nil,1)
  | .lit z, _ => some (num z,bits z)
  | .left, pair a _ => some (a,1)
  | .right, pair _ b => some (b,1)
  | .null, nil => some (num 1,1)
  | .null, _ => some (num 0,1)
  | .order, pair (sym x) (sym y) => some (num (if x ≤ y then 1 else 0),1)
  | .math op, pair (num x) (num y) => some (num (op.act x y),arithmetic width (bits x + bits y))
  | .empty, _ => some (dict .vacant,1)
  | .get, pair (dict d) (num x) => some (get d x)
  | .set, pair (dict d) (pair (num x) v) => some (set d x v)
  | .seek rev, pair (dict d) (pair (num l) (num r)) => some (seek rev d l r)
  | .both f g, a => do
      let (x,i) ← go f a
      let (y,j) ← go g a
      return (pair x y,i+j+1)
  | .seq f g, a => do
      let (x,i) ← go f a
      let (y,j) ← go g x
      return (y,i+j+1)
  | .branch t f g, a => do
      let (num b,i) ← go t a | none
      let (y,j) ← if b = 1 then go f a else if b = 0 then go g a else none
      return (y,i+j+1)
  | .loop f, a => do
      let (pair (num b) x,i) ← go f a | none
      if b = 0 then return (x,i+1)
      if b ≠ 1 then none else
        let (y,j) ← go (.loop f) x
        return (y,i+j+1)
  | .path t f c g, a => do
      let (num b,i) ← go t a | none
      if b = 0 then
        let (z,j) ← go f a
        return (z,i+j+1)
      if b ≠ 1 then none else
        let (u,j) ← go c a
        let (x,k) ← go (.path t f c g) u
        let (z,l) ← go g (pair a x)
        return (z,i+j+l+1+k)
  | .fork t f c g, a => do
      let (num b,i) ← go t a | none
      if b = 0 then
        let (z,j) ← go f a
        return (z,i+j+1)
      if b ≠ 1 then none else
        let (pair u v,j) ← go c a | none
        let (x,k) ← go (.fork t f c g) u
        let (y,m) ← go (.fork t f c g) v
        let (z,l) ← go g (pair a (pair x y))
        return (z,i+j+l+1+k+m)
  | _, _ => none

def interpret (width : Nat) : Nat → Code → Datum α → Option (Datum α × Nat)
  | 0 => fun _ _ => none
  | d+1 => dispatch width (interpret width d)

variable {p : Code} {a b : Datum α} {t n width : Nat}

theorem Executes.replay (r : Executes width p a b t) (h : t ≤ n) :
    interpret width (n+1) p a = some (b,t) := by
  induction r generalizing n <;> try rfl
  case nullNo u => rename_i a; cases a <;> first | contradiction | rfl
  all_goals
    cases n with
    | zero => omega
    | succ d =>
      rw [interpret]
      simp (disch := omega) [dispatch, *]

theorem Executes.unique {p : Code} {a x y : Datum α} {s t : Nat}
    (u : Executes width p a x s) (v : Executes width p a y t) : x = y ∧ s = t := by
  have r := u.replay (Nat.le_add_right s t)
  rw [v.replay (Nat.le_add_left t s)] at r
  exact Prod.mk.inj (Option.some.inj r.symm)

end Two.RAM
