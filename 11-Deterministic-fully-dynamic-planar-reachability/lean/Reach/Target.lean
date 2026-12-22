module
public import Reach.Core

@[expose] public section

/-! The uniform deterministic worst-case target. Input and the two forbidden
minor types are finite. No embedding appears in an update. This file only
defines the target. The RAM has indirect addressing and modular arithmetic. -/
namespace Reach
namespace Model

abbrev Graph (n : Nat) := Rel (Fin n)

def undirected {n : Nat} (G : Graph n) : Graph n := fun x y => G x y ∨ G y x

def branch {n : Nat} (G : Graph n) (B : PredV (Fin n)) : Prop :=
  (∃ x, B x) ∧ ∀ x y, B x → B y →
    Path (fun u v => B u ∧ B v ∧ undirected G u v) x y

/-- Branch sets of an undirected minor in the underlying graph. -/
def minor {k n : Nat} (F : Graph k) (G : Graph n) : Prop :=
  ∃ b : Fin k → PredV (Fin n),
    (∀ i, branch G (b i)) ∧
    (∀ i j x, b i x → b j x → i = j) ∧
    ∀ i j, F i j → ∃ x y, b i x ∧ b j y ∧ undirected G x y

/-- Wagner criterion as the definition of the input class. -/
def planar {n : Nat} (G : Graph n) : Prop :=
  ¬minor (k := 5) (fun i j => i ≠ j) G ∧
  ¬minor (k := 6) (fun i j => (i.val < 3 ∧ 3 ≤ j.val) ∨
                             (j.val < 3 ∧ 3 ≤ i.val)) G

inductive Kind | insert | delete | ask
  deriving DecidableEq, Repr

structure Op (n : Nat) where
  kind : Kind
  a : Fin n
  b : Fin n

def after {n : Nat} (G : Graph n) (o : Op n) : Graph n :=
  match o.kind with
  | .insert => fun x y => G x y ∨ (x = o.a ∧ y = o.b)
  | .delete => fun x y => G x y ∧ ¬(x = o.a ∧ y = o.b)
  | .ask => G

def answer {n : Nat} (G : Graph n) (o : Op n) (bit : Nat) : Prop :=
  o.kind = .ask → bit ≤ 1 ∧ (bit = 1 ↔ Path G o.a o.b)

def inputGraph {n : Nat} (L : List (Fin n × Fin n)) : Graph n :=
  fun x y => (x,y) ∈ L

abbrev Mem := Nat → Nat

def put (M : Mem) (a x : Nat) : Mem := fun b => if b = a then x else M b

def input {n : Nat} (L : List (Fin n × Fin n)) : Mem :=
  let flat := [0,0,0,n,L.length] ++ L.flatMap fun p => [p.1.val, p.2.val]
  fun i => flat[i]?.getD 0

def command {n : Nat} (M : Mem) (o : Op n) : Mem :=
  put (put (put M 0 (match o.kind with
    | .insert => 1 | .delete => 2 | .ask => 3)) 1 o.a.val) 2 o.b.val

inductive BOp | plus | minus | times | div | mod | band | bor | bxor
def applyOp (w : Nat) (op : BOp) (x y : Nat) : Nat :=
  (match op with
   | .plus => x + y
   | .minus => x + 2^w - y
   | .times => x*y
   | .div => x/y
   | .mod => x%y
   | .band => x &&& y
   | .bor => x ||| y
   | .bxor => x ^^^ y) % 2^w

inductive Ins
  | const (dst value : Nat)
  | read (dst ptr : Nat)
  | write (ptr src : Nat)
  | calc (op : BOp) (dst a b : Nat)
  | le (a b yes no : Nat)
  | halt

abbrev Code := List Ins

/-- Each instruction including halt costs one. `s` bounds available words.
Programs are fixed finite lists, independent of n. -/
inductive Run (p : Code) (w s : Nat) : Nat → Mem → Nat → Mem → Prop
  | done {i m} : p[i]? = some .halt → Run p w s i m 1 m
  | const {i m t r d v} : p[i]? = some (.const d v) → d < s →
      Run p w s (i+1) (put m d (v % 2^w)) t r → Run p w s i m (t+1) r
  | read {i m t r d a} : p[i]? = some (.read d a) → d < s → a < s → m a < s →
      Run p w s (i+1) (put m d (m (m a))) t r → Run p w s i m (t+1) r
  | write {i m t r a b} : p[i]? = some (.write a b) → a < s → b < s → m a < s →
      Run p w s (i+1) (put m (m a) (m b)) t r → Run p w s i m (t+1) r
  | calc {i m t r op d a b} : p[i]? = some (.calc op d a b) → d < s → a < s → b < s →
      Run p w s (i+1) (put m d (applyOp w op (m a) (m b))) t r → Run p w s i m (t+1) r
  | test {i m t r a b y z} : p[i]? = some (.le a b y z) → a < s → b < s →
      Run p w s (if m a ≤ m b then y else z) m t r → Run p w s i m (t+1) r

def logScale (n : Nat) := (n+2).log2 + 1

/-- `cost ≤ C log^d(n+2) (n+2)^(a/b)`, over natural numbers. -/
def bound (n a b C d cost : Nat) : Prop :=
  cost^b ≤ (C * (logScale n)^d)^b * (n+2)^a

/-- A uniform pair of fixed programs, near-linear preprocessing and peak space
including all work tables. The invariant is closed under every legal next
operation. Charging an additional constant accounts for I/O in the caller. -/
def OnlineRAM (a b : Nat) : Prop :=
  0 < b ∧ ∃ (init step : Code) (C d : Nat), 0 < C ∧
  ∀ n : Nat, ∃ (s : Nat) (Inv : Graph n → Mem → Prop),
    let w := C * logScale n
    5 + n ≤ s ∧ s ≤ 2^w ∧ bound n 1 1 C d s ∧
    (∀ L : List (Fin n × Fin n), L.Nodup → planar (inputGraph L) →
      5 + 2*L.length ≤ s ∧
      ∃ t M, Run init w s 0 (input L) t M ∧
        bound n 1 1 C d (t + 5 + 2*L.length) ∧ Inv (inputGraph L) M) ∧
    (∀ (G : Graph n) M (o : Op n), planar G → Inv G M → planar (after G o) →
      ∃ t M', Run step w s 0 (command M o) t M' ∧ bound n a b C d (t+4) ∧
        answer G o (M' 0) ∧ Inv (after G o) M')

def BelowDecimal : Prop := ∃ a b, 125*a < 83*b ∧ OnlineRAM a b
def BelowPaper : Prop := ∃ a b, 110*a < 73*b ∧ OnlineRAM a b
def SquareRoot : Prop := OnlineRAM 1 2
def ThreeFifths : Prop := OnlineRAM 3 5

end Model
end Reach
