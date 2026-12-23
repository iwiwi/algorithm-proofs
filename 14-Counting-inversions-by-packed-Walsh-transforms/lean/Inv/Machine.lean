module

public import Std

@[expose] public section
namespace Inv.RAM

/-- Words in a register file or an array of memory. Only bounded addresses are accessible. -/
abbrev Tape := Nat → Nat

/-- A constant number of disjoint banks. Each bank has the same address bound. -/
abbrev Bank := Fin 32
abbrev Heap := Bank → Tape

/-- Changing a single word, leaving every other address unchanged. -/
def put {α β : Type} [DecidableEq α] (m : α → β) (a : α) (x : β) : α → β :=
  fun j => if j = a then x else m j

/-- A store in a specified bank. -/
def wr (m : Heap) (b : Bank) (a x : Nat) := put m b (put (m b) a x)

/-- Unsigned operations. Subtraction saturates at zero. Shifts are by fewer than w bits.
Division and remainder are used only with positive divisors. -/
inductive Op where
  | add | sub | mul | div | rem | shl | shr | lt

/-- Exact result, subject to the input and output checks of the machine. -/
def Op.act (x y : Nat) : Op → Nat
  | .add => x + y
  | .sub => x - y
  | .mul => x * y
  | .div => x / y
  | .rem => x % y
  | .shl => x <<< y
  | .shr => x >>> y
  | .lt => if x < y then 1 else 0

/-- Conditions specific to each operation. -/
def Op.ok (w y : Nat) : Op → Prop
  | .div | .rem => 0 < y
  | .shl | .shr => y < w
  | _ => True

/-- Side-effect-free register expressions. Register names are literal parts of the program. -/
inductive E where
  | lit (k : Nat)
  | reg (r : Nat)
  | read (b : Bank) (a : E)
  | bin (op : Op) (x y : E)

/-- Each expression node costs one operation, including literal and register operands. -/
def E.cost : E → Nat
  | .lit _ | .reg _ => 1
  | .read _ a => a.cost + 1
  | .bin _ x y => x.cost + y.cost + 1

/-- Successful evaluation with w-bit unsigned words and s cells per bank.
Overflow and out-of-bounds accesses have no evaluation rule. -/
inductive Eval (w s : Nat) (r : Tape) (m : Heap) : E → Nat → Prop
  | lit {k} : k < 2^w → Eval w s r m (.lit k) k
  | reg {i} : r i < 2^w → Eval w s r m (.reg i) (r i)
  | read {b a i} : Eval w s r m a i → i < s → m b i < 2^w →
      Eval w s r m (.read b a) (m b i)
  | bin {op x y u v} : Eval w s r m x u → Eval w s r m y v →
      Op.ok w v op → Op.act u v op < 2^w →
      Eval w s r m (.bin op x y) (Op.act u v op)

/-- Finite, nonrecursive structured RAM code. A scoped register binding and the
loop index are immutable within their bodies apart from lexical shadowing. -/
inductive Code where
  | skip
  | store (b : Bank) (a v : E)
  | seq (p q : Code)
  | bind (i : Nat) (x : E) (p : Code)
  | branch (x : E) (yes no : Code)
  | repeat (i : Nat) (n : E) (body : Code)

/-- Resource semantics. Each command has a time budget t. Every loop iteration
must execute the same body on the preceding memory, with its own finite budget.
The bound is evaluated once. The counter runs from zero up to the bound excluded. -/
inductive Run (w s : Nat) : Code → Tape → Heap → Heap → Nat → Prop
  | skip {r m} : Run w s .skip r m m 1
  | store {b a v i x r m} : Eval w s r m a i → i < s → Eval w s r m v x →
      Run w s (.store b a v) r m (wr m b i x) (a.cost + v.cost + 1)
  | seq {p q r m u v t t'} : Run w s p r m u t → Run w s q r u v t' →
      Run w s (.seq p q) r m v (t + t' + 1)
  | bind {i x p r m u k t} : Eval w s r m x k → Run w s p (put r i k) m u t →
      Run w s (.bind i x p) r m u (x.cost + t + 1)
  | yes {x p q r m u k t} : Eval w s r m x k → 0 < k → Run w s p r m u t →
      Run w s (.branch x p q) r m u (x.cost + t + 1)
  | no {x p q r m u t} : Eval w s r m x 0 → Run w s q r m u t →
      Run w s (.branch x p q) r m u (x.cost + t + 1)
  | repeat {i n p r m u k} (ms : Nat → Heap) (ts : Nat → Nat) :
      Eval w s r m n k → ms 0 = m → ms k = u →
      (∀ j, j < k → Run w s p (put r i j) (ms j) (ms (j+1)) (ts j)) →
      Run w s (.repeat i n p) r m u (n.cost + 2 + 2*k + ((List.range k).map ts).sum)
  | more {p r m u t t'} : Run w s p r m u t → t ≤ t' → Run w s p r m u t'

/-- Initially only register zero, containing the length, may be nonzero. -/
def init (n : Nat) : Tape := fun i => if i = 0 then n else 0

/-- The input occupies bank zero in position order. No tables are supplied. -/
def start (xs : List Nat) : Heap := fun b i =>
  if b = 0 then xs[i]?.getD 0 else 0

end Inv.RAM
