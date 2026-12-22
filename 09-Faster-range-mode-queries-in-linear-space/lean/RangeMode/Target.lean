module

public import RangeMode.Spec

@[expose] public section

/-! A concrete uniform deterministic word RAM. All data words are represented
by naturals below 2^w. Registers and code addresses are *literal* indices in
a finite program. There is no indirect indexing of code or registers. -/
namespace RangeMode.RAM

inductive Op where
  | add | sub | mul | div | rem | band | bor | bxor | shl | shr
deriving DecidableEq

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

inductive Instr where
  | const (dst lit : Nat)
  | binary (op : Op) (dst a b : Nat)
  | load (dst addr : Nat)
  | store (addr src : Nat)
  | branchLE (a b target : Nat)
  | halt
deriving DecidableEq

abbrev Program := List Instr
abbrev Tape := Nat → Nat

structure State where
  pc : Nat
  reg : Tape
  mem : Tape

def put (t : Tape) (idx x : Nat) : Tape := fun j => if j = idx then x else t j

def init (regs : List Nat) (mem : Tape) : State :=
  ⟨0, fun j => regs[j]?.getD 0, mem⟩

def exec (w : Nat) (s : State) : Instr → State
  | .const d k => ⟨s.pc+1, put s.reg d (k % (2^w)), s.mem⟩
  | .binary op d a b => ⟨s.pc+1, put s.reg d (op.apply w (s.reg a) (s.reg b)), s.mem⟩
  | .load d a => ⟨s.pc+1, put s.reg d (s.mem (s.reg a)), s.mem⟩
  | .store a b => ⟨s.pc+1, s.reg, put s.mem (s.reg a) (s.reg b)⟩
  | .branchLE a b t => ⟨if s.reg a ≤ s.reg b then t else s.pc+1, s.reg, s.mem⟩
  | .halt => s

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

def Small (w : Nat) (t : Tape) := ∀ a, t a < 2 ^ w
def Valid (w : Nat) (s : State) := Small w s.reg ∧ Small w s.mem

theorem small_put {w : Nat} {t : Tape} (h : Small w t) (i : Nat) {x : Nat}
    (b : x < 2 ^ w) : Small w (put t i x) := by
  intro j
  unfold put
  split
  · exact b
  · exact h j

theorem run_valid {p : Program} {s : State} {w : Nat}
    (h : Valid w s) (t : Nat) : Valid w (run p w s t) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [run]
    have hm : 0 < 2^w := Nat.pow_pos (by decide)
    dsimp only
    split
    · exact ih
    · rename_i i _
      cases i with
      | const => exact ⟨small_put ih.1 _ (Nat.mod_lt _ hm), ih.2⟩
      | binary => exact ⟨small_put ih.1 _ (Nat.mod_lt _ hm), ih.2⟩
      | load => exact ⟨small_put ih.1 _ (ih.2 _), ih.2⟩
      | store => exact ⟨ih.1, small_put ih.2 _ (ih.1 _)⟩
      | branchLE | halt => exact ih

/-- Only the first s output words are retained. The query gets the length
    as an additional header word. Inputs have no free persistent copy. -/
def retained (pre : State) (s : Nat) : Tape :=
  fun i => if i < s then pre.mem i else 0

def words (c n : Nat) := c * (n.log2 + 1)

def startPre (A : List Nat) := init [A.length] (fun i => A[i]?.getD 0)

def startQuery (pre : State) (n l r : Nat) :=
  init [n, l, r, pre.reg 0] (retained pre (pre.reg 0))

/-- k parameterizes the exponent 1/2 - 1/(2 k). Any fixed positive
    polynomial saving implies one of this form by taking k large enough. -/
def Fast (C k n t : Nat) := t ^ (2*k) ≤ C * n ^ (k-1)

/-- Uniform exact static online range mode, including a linear index and
    worst-case time. The preprocessing run may take arbitrarily many steps.
    Programs are fixed before n and A. Each call starts from the same index. -/
def Solves (build query : Program) (c C k : Nat) : Prop :=
  ∀ (A : List Nat), 0 < A.length →
    (∀ x ∈ A, x < 2 ^ words c A.length) →
    ∃ (p : Nat) (index : State),
      Finishes build (words c A.length) (startPre A) p index ∧
      index.reg 0 + 1 ≤ C * A.length ∧
      ∀ l r, l < r → r ≤ A.length →
        ∃ (t : Nat) (out : State),
          Finishes query (words c A.length) (startQuery index A.length l r) t out ∧
          Fast C k A.length t ∧ Exact A l r (out.reg 0)

/-- Open target. This is a proposition, not a postulate. -/
def Target : Prop :=
  ∃ (build query : Program) (c C k : Nat), 0 < c ∧ 0 < C ∧ 0 < k ∧ Solves build query c C k

end RangeMode.RAM
