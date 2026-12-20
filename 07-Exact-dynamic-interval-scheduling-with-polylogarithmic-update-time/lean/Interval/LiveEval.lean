module

public import Interval.LiveHistory

@[expose] public section

namespace Interval.Live
open Direct
open OrderedKeys (Token Tree Slots finish)
variable {τ : Domain}

namespace Eval

/- A comparison-RAM evaluation tree. One visit is one bounded local
case (including constant arithmetic, tests, record reads, and writes).
Sequence reuses local space. A hold is a region of the scratch stack
reserved for the duration of its body. It need not be initialized.
The call site pays for the cursor changes. No trace is stored at run
time. We interpret it by the two folds below. -/
inductive Trace where
  | done
  | visit
  | seq (first second : Trace)
  | hold (blocks : Nat) (body : Trace)
deriving Inhabited

scoped infixr:64 " ⋄ " => Trace.seq

def Trace.time : Trace → Nat
  | .done => 0
  | .visit => 1
  | .seq a b => a.time + b.time
  | .hold _ b => b.time

def Trace.high : Trace → Nat
  | .done | .visit => 0
  | .seq a b => max a.high b.high
  | .hold n b => n + b.high

/-- One active record including its caller's saved fields. -/
def call (body : Trace) : Trace := .hold 1 (.visit ⋄ body)
def leaf : Trace := .hold 1 .visit

/-- One constant-work iteration for each input element. -/
def scanList {α : Type} : List α → Trace
  | [] => .done
  | _::xs => .visit ⋄ scanList xs

/-- A count-controlled loop. Each iteration is in the caller's frame. -/
def repeatVisit : Nat → Trace
  | 0 => .done
  | n+1 => .visit ⋄ repeatVisit n

@[simp] theorem call_time (t : Trace) : (call t).time = 1+t.time := rfl
@[simp] theorem call_high (t : Trace) : (call t).high = 1+t.high := by simp [call,Trace.high]
@[simp] theorem leaf_time : leaf.time = 1 := rfl
@[simp] theorem leaf_high : leaf.high = 1 := rfl

@[simp] theorem scan_time {α : Type} (xs : List α) : (scanList xs).time = xs.length := by
  induction xs <;> simp_all [scanList,Trace.time,Nat.add_comm]

@[simp] theorem scan_high {α : Type} (xs : List α) : (scanList xs).high = 0 := by
  induction xs <;> simp_all [scanList,Trace.high]

@[simp] theorem repeat_time (n : Nat) : (repeatVisit n).time = n := by
  induction n <;> simp_all [repeatVisit,Trace.time,Nat.add_comm]

@[simp] theorem repeat_high (n : Nat) : (repeatVisit n).high = 0 := by
  induction n <;> simp_all [repeatVisit,Trace.high]

structure Proc (α : Type) where
  value : α
  code : Trace

def Proc.pure {α : Type} (x : α) : Proc α := ⟨x,leaf⟩

/-- The output agrees and the two resource observations have
independent bounds. -/
structure Meets {α : Type} (r : Proc α) (x : α) (time high : Nat) : Prop where
  eq : r.value = x
  ticks : r.code.time ≤ time
  space : r.code.high ≤ high

/-- Work in the recursive lookup procedures is kept exactly, so the
caller may compose the times rather than taking uniform maxima. -/
structure Exact {α : Type} (r : Proc α) (x : α) (time high : Nat) : Prop where
  eq : r.value = x
  ticks : r.code.time = time
  space : r.code.high ≤ high

theorem Exact.meets {α : Type} {r : Proc α} {x : α} {t s : Nat} (e : Exact r x t s) :
    Meets r x t s := ⟨e.eq,Nat.le_of_eq e.ticks,e.space⟩

theorem Meets.raise {α : Type} {r : Proc α} {x : α} {t s t' s' : Nat} (e : Meets r x t s)
    (time : t ≤ t') (space : s ≤ s') : Meets r x t' s' :=
  ⟨e.eq,Nat.le_trans e.ticks time,Nat.le_trans e.space space⟩

end Eval
end Interval.Live
