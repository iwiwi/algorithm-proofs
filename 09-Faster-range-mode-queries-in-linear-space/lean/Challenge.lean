module

public import Std

@[expose] public section

/-!
# Faster range mode queries in linear space

A static array is given once. A request for positions l+1 through z in
one-based notation is represented by the nonempty slice [l,z). The
answer may be any key attaining the maximum multiplicity there.

For length n ≥ 1 let L be its bit length and J the bit length of L.
With unsigned 20L-bit words, the scale B has order √(nJ)/L². Construction
uses O(n²/B) steps and O(n) words in total. The index occupies at most
16385n words. Each call takes O(B) steps and O(B) scratch words, even
when requests depend on previous answers. The constants can be very large.
-/

namespace RangeMode

/-- A member whose count is at least the count of every key. Ties are allowed. -/
def IsMode {α : Type} [DecidableEq α] (xs : List α) (x : α) : Prop :=
  x ∈ xs ∧ ∀ y, xs.count y ≤ xs.count x

/-- Drop the first l entries, then take the next r − l entries. -/
def slice {α : Type} (xs : List α) (l r : Nat) : List α :=
  (xs.drop l).take (r - l)

/-- The request is legal and x is a mode of the requested slice. -/
def Exact {α : Type} [DecidableEq α] (A : List α) (l r : Nat) (x : α) : Prop :=
  l < r ∧ r ≤ A.length ∧ IsMode (slice A l r) x

end RangeMode

namespace RangeMode.RAM

/-- Binary operations of the machine, including unsigned arithmetic and logical shifts. -/
inductive Op where
  | add | sub | mul | div | rem | band | bor | bxor | shl | shr
deriving DecidableEq

/-- Unsigned operations modulo 2^w on valid words. Shifts by at least w give zero.
Division by zero gives zero and remainder by zero returns the dividend. -/
def Op.apply (op : Op) (w x y : Nat) : Nat :=
  let m := 2 ^ w
  (match op with
  | .add => x + y
  | .sub => x + m - y
  | .mul => x * y
  | .div => x / y
  | .rem => x % y
  | .band => x &&& y
  | .bor => x ||| y
  | .bxor => x ^^^ y
  | .shl => if y < w then x <<< y else 0
  | .shr => if y < w then x >>> y else 0) % m

/-- Each instruction costs one step. Operands and destinations name fixed registers.
Loads and stores address memory indirectly. A successful comparison jumps to target. -/
inductive Instr where
  | const (dst lit : Nat)
  | binary (op : Op) (dst a b : Nat)
  | load (dst addr : Nat)
  | store (addr src : Nat)
  | branchLE (a b target : Nat)
  | halt
deriving DecidableEq

/-- A finite list of instructions, with positions numbered from zero. -/
abbrev Program := List Instr
/-- An array of natural numbers indexed by addresses or register numbers.
Word bounds and access limits are specified separately. -/
abbrev Tape := Nat → Nat

/-- The instruction position, register file and memory at a step boundary. -/
structure State where
  pc : Nat
  reg : Tape
  mem : Tape

/-- Change only the entry at idx. -/
def put (t : Tape) (idx x : Nat) : Tape := fun j => if j = idx then x else t j

/-- Start at the first instruction with the given registers, all others zero. -/
def init (regs : List Nat) (mem : Tape) : State :=
  ⟨0, fun j => regs[j]?.getD 0, mem⟩

/-- One instruction transition. Constants are reduced to the word width.
A halt leaves the state unchanged. -/
def exec (w : Nat) (s : State) : Instr → State
  | .const d k => ⟨s.pc+1, put s.reg d (k % (2^w)), s.mem⟩
  | .binary op d a b => ⟨s.pc+1, put s.reg d (op.apply w (s.reg a) (s.reg b)), s.mem⟩
  | .load d a => ⟨s.pc+1, put s.reg d (s.mem (s.reg a)), s.mem⟩
  | .store a b => ⟨s.pc+1, s.reg, put s.mem (s.reg a) (s.reg b)⟩
  | .branchLE a b t => ⟨if s.reg a ≤ s.reg b then t else s.pc+1, s.reg, s.mem⟩
  | .halt => s

/-- State after the given number of transitions, frozen on halt or missing code. -/
def run (p : Program) (w : Nat) (s : State) : Nat → State
  | 0 => s
  | t+1 =>
    let a := run p w s t
    match p[a.pc]? with
    | none => a
    | some i => exec w a i

/-- The last step checks the halt instruction and reads the output in r0.
    Falling off the code never counts as halting. -/
def Finishes (p : Program) (w : Nat) (s : State) (steps : Nat) (out : State) : Prop :=
  0 < steps ∧ run p w s (steps-1) = out ∧ p[out.pc]? = some .halt

/-- All entries fit in w unsigned bits. -/
def Small (w : Nat) (t : Tape) := ∀ a, t a < 2 ^ w
/-- All registers and memory cells contain words of width w. -/
def Valid (w : Nat) (s : State) := Small w s.reg ∧ Small w s.mem

/-- Word width for multiplier c and length n. The theorem uses c = 20. -/
def words (c n : Nat) := c * (n.log2 + 1)

/-- Construction starts with length in register zero and the array at address zero.
All remaining registers and memory cells are zero. -/
def startPre (A : List Nat) := init [A.length] (fun i => A[i]?.getD 0)

end RangeMode.RAM

namespace RangeMode.Machine
open RAM

/-- Every address used, including on a load, must lie in the stated work area. -/
def Access (M : Nat) (s : State) : Instr → Prop
  | .load _ a => s.reg a < M
  | .store a _ => s.reg a < M
  | _ => True

/-- Every load and store during the first t instructions uses an address below M. -/
def Within (M : Nat) (p : Program) (w : Nat) (s : State) (t : Nat) :=
  ∀ i, i < t → ∀ ins, p[(run p w s i).pc]? = some ins → Access M (run p w s i) ins

end RangeMode.Machine

namespace RangeMode.AG
open RAM Machine

/-- Equality of the first k memory cells, starting at address zero. -/
def EqTo (k : Nat) (x y : Tape) : Prop := ∀ i<k, x i=y i

/-- Queries may depend on the entire history of returned words, most
recent first. The policy never appears in the machine's input. -/
abbrev Policy := List Nat → Nat × Nat

/-- For every answer history, the policy asks for a nonempty subinterval of the array. -/
def Lawful (n : Nat) (policy : Policy) :=
  ∀ history, (policy history).1<(policy history).2 ∧ (policy history).2≤n

/-- Fresh argument registers at each invocation. Memory for the next
invocation is exactly the halted memory of this one. -/
def Dialogue (q : Program) (A : List Nat) (h budget : Nat) (policy : Policy) :
    Nat → List Nat → Tape → Prop
  | 0, _, _ => True
  | k+1, history, m =>
    let req := policy history
    let s := init [A.length,req.1,req.2,h] m
    let w := words 20 A.length
    ∃ t out, Valid w s ∧ Finishes q w s t out ∧ t≤budget ∧
      Within (h+budget) q w s t ∧ (∀ j≤t, EqTo h (run q w s j).mem m) ∧
      out.mem=m ∧ Exact A req.1 req.2 (out.reg 0) ∧
      Dialogue q A h budget policy k (out.reg 0::history) out.mem

end RangeMode.AG

namespace RangeMode
open RAM Machine AG

/-- One positive scale, two fixed finite programs and positive absolute constants
work for all nonempty arrays of admissible words. The two scale inequalities
bound B from below and the per-call budget cB from above. If h is the
retained length in register zero, the first h cells stay unchanged throughout
a query. Scratch starts at h and the entire memory is restored on return.
The last clause covers every finite number of calls under every lawful policy. -/
def StaticMode : Prop :=
  ∃ size : Nat → Nat, (∀ n, 0 < size n) ∧
    ∃ (build ask : Program) (C c R : Nat), 0<C ∧ 0<c ∧ 0<R ∧
      ∀ A : List Nat, 0<A.length → (∀ x∈A, x<2^words 20 A.length) →
        let n := A.length
        let w := words 20 n
        let L := n.log2+1
        let J := L.log2+1
        let B := size n
        let budget := c*B
        ∃ t p, Finishes build w (startPre A) t p ∧ Valid w p ∧
          Within (C*n) build w (startPre A) t ∧ t*B≤C*n^2 ∧
          p.reg 0+1≤16385*n ∧ (∀ i, p.reg 0≤i → p.mem i=0) ∧
          n*J≤R*B^2*L^4 ∧ budget^2*L^4≤R*n*J ∧
          (∀ l z, l<z → z≤n →
            let s := init [n,l,z,p.reg 0] p.mem
            ∃ j out, Valid w s ∧ Finishes ask w s j out ∧ j≤budget ∧
              Within (p.reg 0+budget) ask w s j ∧
              (∀ k≤j, ∀ i<p.reg 0, (run ask w s k).mem i=p.mem i) ∧
              out.mem=p.mem ∧ Exact A l z (out.reg 0)) ∧
          ∀ policy, Lawful n policy → ∀ k, Dialogue ask A (p.reg 0) budget policy k [] p.mem

/-- Uniform exact online range mode with linear space, O(n²/B) construction
time and O(B) worst-case query time, where B has order √(nJ)/L². -/
theorem static_mode : StaticMode := by
  sorry

end RangeMode
