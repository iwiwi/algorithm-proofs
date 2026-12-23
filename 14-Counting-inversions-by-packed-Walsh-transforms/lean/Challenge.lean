module

public import Std

@[expose] public section

/-!
# Counting inversions on a uniform word RAM

Each theorem asks for a single finite program working at every length,
including zero. The first takes permutations of 0 through n−1. The second
takes arbitrary unsigned words and permits ties. The third takes the same
keys in wider words and excludes division and remainder. The fourth also
excludes multiplication. Each of these programs writes the strict inversion count
to cell zero of bank one. The two vector theorems also give the number
of inversions ending at each input index, simultaneously in bank nine.
The rectangle theorem takes two lists and gives every query count in
bank five. It reserves 256(n+1) words per bank for combined length n.

Let K be the bit length of n, at least one, and H the bit length of K.
The quartic inequalities give worst-case time
O((n+1) √K H^(−1/4) 2^O((1+log log H)^2)) including all preparation.
The logarithm of zero is defined to be zero. Each of 32 banks has at most
32(n+1) words in the first two results, 96(n+1) in the third, and
128(n+1) in the fourth. All four include an address-space bound for the concatenated banks.

Registers have literal names in the fixed program. Each operand, result,
shift count and memory address is checked. The final rule of Run only
increases the budget. Initially the length and input are present, and
all other cells read as zero. Every auxiliary table must be built.

The last theorem spells out the asymptotic comparison for the fourth
machine. For any positive fixed loss one may choose Q large enough that
1/(4Q) is at most that loss. No such choice occurs in the program.
-/

namespace Inv.RAM

/-- Words in a register file or an array of memory. Only bounded addresses are accessible. -/
abbrev Tape := Nat → Nat

/-- A constant number of disjoint banks. Each bank has the same address bound. -/
abbrev Bank := Fin 32

/-- A memory state gives the value at each address of each bank. -/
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

namespace Inv

/-- Count index pairs with the earlier value strictly larger. The two range
bounds keep every access in the list. The default value is never needed. -/
def inversions (xs : List Nat) : Nat :=
  ((List.range xs.length).map fun i =>
    ((List.range xs.length).map fun j =>
      if i < j ∧ xs[j]?.getD 0 < xs[i]?.getD 0 then 1 else 0).sum).sum

/-- Count inversions ending at a given in-range zero-based index. -/
def inversionsEndingAt (xs : List Nat) (i : Nat) : Nat :=
  ((List.range i).map fun j => if xs[i]?.getD 0 < xs[j]?.getD 0 then 1 else 0).sum

end Inv

namespace Inv

abbrev Point := Nat × Nat
abbrev Rectangle := Point × Point

/-- Count with multiplicity in a closed axis-aligned rectangle. -/
def inRectangle (ps : List Point) (q : Rectangle) : Nat :=
  (ps.filter fun p =>
    decide (q.1.1 ≤ p.1 ∧ p.1 ≤ q.2.1 ∧ q.1.2 ≤ p.2 ∧ p.2 ≤ q.2.2)).length

namespace RAM

/-- Separate ordinary coordinates. The first two banks contain the lower and
upper x coordinates, the next two contain the lower and upper y coordinates.
Each bank begins with the point coordinates followed by the query endpoints. -/
def planeColumn (ps : List Point) (qs : List Rectangle) (b : Bank) : List Nat :=
  if b.val = 0 then ps.map Prod.fst ++ qs.map (fun q => q.1.1) else
  if b.val = 1 then ps.map Prod.fst ++ qs.map (fun q => q.2.1) else
  if b.val = 2 then ps.map Prod.snd ++ qs.map (fun q => q.1.2) else
  if b.val = 3 then ps.map Prod.snd ++ qs.map (fun q => q.2.2) else []

/-- The four arrays and the point count start at the indicated offset.
The area below them is reserved for the calculation. -/
def planeStart (ps : List Point) (qs : List Rectangle) : Heap :=
  fun b i =>
    let d := 128*(ps.length + qs.length + 1)
    if i < d then 0 else
    if b.val = 4 ∧ i = d then ps.length else (planeColumn ps qs b)[i-d]?.getD 0

end RAM
end Inv

namespace Inv.RAM

/-- One uniform program for strict inversion counting on permutations.
The quartic inequality avoids real-valued rounding conventions. The
logarithms are binary and the machine cost includes all preprocessing. -/
theorem exact_inversion_bound :
    ∃ p : Code, ∀ xs : List Nat, xs.Perm (List.range xs.length) →
      let n := xs.length
      let K := n.log2 + 1
      let H := K.log2 + 1
      let J := min (512*(H.log2.sqrt+1)) (2097152*Nat.pow (H.log2.log2+1) 2)
      let w := 16 * (K + 1)
      let s := 16 * Nat.pow 2 K
      s ≤ 32*(n+1) ∧ 32*s ≤ Nat.pow 2 w ∧
      ∃ out t, Run w s p (init n) (start xs) out t ∧
        out 1 0 = inversions xs ∧
        Nat.pow t 4 * H ≤ Nat.pow (n+1) 4 * Nat.pow K 2 * Nat.pow 2 J := by
  sorry

/-- The same guarantee for arbitrary unsigned input words, including ties.
The machine constructs stable ranks and pays for this conversion. -/
theorem exact_word_inversion_bound :
    ∃ p : Code, ∀ xs : List Nat,
      let n := xs.length
      let K := n.log2 + 1
      let H := K.log2 + 1
      let J := min (512*(H.log2.sqrt+1)) (2097152*Nat.pow (H.log2.log2+1) 2)
      let w := 16 * (K + 1)
      let s := 16 * Nat.pow 2 K
      (∀ y ∈ xs, y < Nat.pow 2 w) →
      s ≤ 32*(n+1) ∧ 32*s ≤ Nat.pow 2 w ∧
      ∃ out t, Run w s p (init n) (start xs) out t ∧
        out 1 0 = inversions xs ∧
        Nat.pow t 4 * H ≤ Nat.pow (n+1) 4 * Nat.pow K 2 * Nat.pow 2 J := by
  sorry

/-- A division-free expression contains neither quotient nor remainder,
including in its read addresses. -/
def E.plain : E → Prop
  | .lit _ | .reg _ => True
  | .read _ i => i.plain
  | .bin .div _ _ | .bin .rem _ _ => False
  | .bin _ x y => x.plain ∧ y.plain

/-- This checks all instructions, both arms of every conditional and all
loop bounds, without using any assumption about the input. -/
def Code.plain : Code → Prop
  | .skip => True
  | .store _ i x => i.plain ∧ x.plain
  | .seq p q => p.plain ∧ q.plain
  | .bind _ e p | .repeat _ e p => e.plain ∧ p.plain
  | .branch e p q => e.plain ∧ p.plain ∧ q.plain

/-- Eliminating quotient and remainder. The fixed multiplier c covers the
expansion of the finite code. The inputs occupy the low eighth of each
wider word and the machine uses three times the bank capacity. -/
theorem division_free_inversion_bound :
    ∃ (p : Code) (c : Nat), p.plain ∧ ∀ xs : List Nat,
      let n := xs.length
      let K := n.log2 + 1
      let H := K.log2 + 1
      let J := min (512*(H.log2.sqrt+1)) (2097152*Nat.pow (H.log2.log2+1) 2)
      let w := 128 * (K + 1)
      let s := 48 * Nat.pow 2 K
      (∀ y ∈ xs, y < Nat.pow 2 (16 * (K+1))) →
      s ≤ 96*(n+1) ∧ 32*s ≤ Nat.pow 2 w ∧
      ∃ out t, Run w s p (init n) (start xs) out t ∧
        out 1 0 = inversions xs ∧
        Nat.pow t 4 * H ≤ c * (Nat.pow (n+1) 4 * Nat.pow K 2 *
          Nat.pow 2 J) := by
  sorry

/-- Expressions with just addition, truncated subtraction, comparison,
left and right shifts, and memory reads. -/
def E.addShift : E → Prop
  | .lit _ | .reg _ => True
  | .read _ i => i.addShift
  | .bin .mul _ _ | .bin .div _ _ | .bin .rem _ _ => False
  | .bin _ x y => x.addShift ∧ y.addShift

def Code.addShift : Code → Prop
  | .skip => True
  | .store _ i x => i.addShift ∧ x.addShift
  | .seq p q => p.addShift ∧ q.addShift
  | .bind _ e p | .repeat _ e p => e.addShift ∧ p.addShift
  | .branch e p q => e.addShift ∧ p.addShift ∧ q.addShift

/-- The same time order without multiplication, division, remainder or
bitwise Boolean operations. The source keys are unchanged. The code uses
only addition, truncated subtraction, comparison, shifts and memory. -/
theorem multiplication_free_inversion_bound :
    ∃ (p : Code) (c : Nat), p.addShift ∧ ∀ xs : List Nat,
      let n := xs.length
      let K := n.log2 + 1
      let H := K.log2 + 1
      let J := min (512*(H.log2.sqrt+1)) (2097152*Nat.pow (H.log2.log2+1) 2)
      let w := 128 * (K + 1)
      let s := 64 * Nat.pow 2 K
      (∀ y ∈ xs, y < Nat.pow 2 (16 * (K+1))) →
      s ≤ 128*(n+1) ∧ 32*s ≤ Nat.pow 2 w ∧
      ∃ out t, Run w s p (init n) (start xs) out t ∧
        out 1 0 = inversions xs ∧
        Nat.pow t 4 * H ≤ c * (Nat.pow (n+1) 4 * Nat.pow K 2 *
          Nat.pow 2 J) := by
  sorry

/-- The full inversion vector in the same time. Cell i of bank nine
receives the number of earlier keys strictly larger than key i. -/
theorem exact_word_inversion_vector :
    ∃ p : Code, ∀ xs : List Nat,
      let n := xs.length
      let K := n.log2 + 1
      let H := K.log2 + 1
      let J := min (512*(H.log2.sqrt+1)) (2097152*Nat.pow (H.log2.log2+1) 2)
      let w := 16 * (K + 1)
      let s := 16 * Nat.pow 2 K
      (∀ y ∈ xs, y < Nat.pow 2 w) →
      s ≤ 32*(n+1) ∧ 32*s ≤ Nat.pow 2 w ∧
      ∃ out t, Run w s p (init n) (start xs) out t ∧
        out 1 0 = inversions xs ∧
        (∀ i, i < n → out 9 i = inversionsEndingAt xs i) ∧
        Nat.pow t 4 * H ≤ Nat.pow (n+1) 4 * Nat.pow K 2 * Nat.pow 2 J := by
  sorry

/-- All entries and the total using addition, truncated subtraction,
comparison, shifts and memory access. Ties contribute zero. -/
theorem multiplication_free_inversion_vector :
    ∃ (p : Code) (c : Nat), p.addShift ∧ ∀ xs : List Nat,
      let n := xs.length
      let K := n.log2 + 1
      let H := K.log2 + 1
      let J := min (512*(H.log2.sqrt+1)) (2097152*Nat.pow (H.log2.log2+1) 2)
      let w := 128 * (K + 1)
      let s := 64 * Nat.pow 2 K
      (∀ y ∈ xs, y < Nat.pow 2 (16 * (K+1))) →
      s ≤ 128*(n+1) ∧ 32*s ≤ Nat.pow 2 w ∧
      ∃ out t, Run w s p (init n) (start xs) out t ∧
        out 1 0 = inversions xs ∧
        (∀ i, i < n → out 9 i = inversionsEndingAt xs i) ∧
        Nat.pow t 4 * H ≤ c * (Nat.pow (n+1) 4 * Nat.pow K 2 *
          Nat.pow 2 J) := by
  sorry

/-- All closed rectangle counts with multiplicity. The inputs are points
and pairs of opposite corners. Queries are answered in order in bank five.
The program uses addition, truncated subtraction, shifts and comparisons. -/
theorem offline_rectangle_bound :
    ∃ (p : Code) (c : Nat), p.addShift ∧ ∀ (ps : List Point) (qs : List Rectangle),
      let n := ps.length + qs.length
      let K := n.log2 + 1
      let H := K.log2 + 1
      let J := min (512*(H.log2.sqrt+1)) (2097152*Nat.pow (H.log2.log2+1) 2)
      let w := 128 * (K + 1)
      let s := 256 * (n + 1)
      let U := Nat.pow 2 (16 * (K+1))
      (∀ p ∈ ps, p.1 < U ∧ p.2 < U) →
      (∀ q ∈ qs, (q.1.1 < U ∧ q.1.2 < U) ∧ (q.2.1 < U ∧ q.2.2 < U) ∧
        q.1.1 ≤ q.2.1 ∧ q.1.2 ≤ q.2.2) →
      32*s ≤ Nat.pow 2 w ∧
      ∃ out t, Run w s p (init n) (planeStart ps qs) out t ∧
        (∀ i, ∀ h : i < qs.length, out 5 i = inRectangle ps qs[i]) ∧
        Nat.pow t 4 * H ≤ c * (Nat.pow (n+1) 4 * Nat.pow K 2 *
          Nat.pow 2 J) := by
  sorry

/-- The addition-and-shift time is little-o of every fixed-loss envelope.
For Q=q+1 the reference time is (n+1)√K H^(-1/4+1/(4Q)).
After taking the 4Q-th power the saving exceeds any prescribed factor D.
The program is independent of both parameters. -/
theorem every_fixed_loss :
    ∃ p : Code, p.addShift ∧ ∀ q D : Nat, ∃ n₀ : Nat, ∀ xs : List Nat,
      let n := xs.length
      let K := n.log2 + 1
      let H := K.log2 + 1
      let Q := q+1
      n₀ ≤ n → (∀ y ∈ xs, y < Nat.pow 2 (16 * (K+1))) →
      ∃ out t, Run (128*(K+1)) (64*Nat.pow 2 K) p (init n) (start xs) out t ∧
        out 1 0 = inversions xs ∧
        D * Nat.pow t (4*Q) * Nat.pow H Q ≤ Nat.pow (n+1) (4*Q) * Nat.pow K (2*Q) * H := by
  sorry

end Inv.RAM
