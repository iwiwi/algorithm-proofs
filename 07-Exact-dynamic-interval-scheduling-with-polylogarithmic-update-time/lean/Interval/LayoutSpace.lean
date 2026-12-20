module

public import Interval.RegisterTheorem

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Layout

open Storage (entry after Banks)

/-- Eight disjoint address ranges. The two array banks can exchange
roles without any move. The others are for the host, scratch, input,
the handle stack, the output and local registers. A reserved address
does not have to be initialized before its first use. -/
def blocks (n : Nat) := 32*K*n
def words (n : Nat) := 8*Device.limit*n

theorem block_count (n : Nat) : 4096 * blocks n = Device.limit*n := by
  unfold blocks Device.limit Engine.limit K
  omega

theorem volume (n : Nat) : 4096*(8*blocks n) = words n := by
  have := block_count n
  simp only [words,Nat.mul_assoc]
  omega

structure Location (n : Nat) where
  range : Fin 8
  index : Fin (blocks n)
  offset : Fin 4096

def address {n : Nat} (p : Location n) :=
  4096*(p.range.val*blocks n + p.index.val) + p.offset.val

variable {n : Nat}

theorem higher {a b j : Nat} (lt : a < b) (fit : j < blocks n) :
    a*blocks n+j < b*blocks n := by
  have := Nat.mul_le_mul_right (blocks n) lt
  rw [Nat.succ_mul] at this
  omega

theorem address_bound (p : Location n) : address p < words n := by
  have := higher p.range.isLt p.index.isLt
  rw [← volume,address]
  omega

theorem separate {p q : Location n} (e : address p = address q) : p = q := by
  unfold address at e
  have cell : p.range.val*blocks n + p.index.val = q.range.val*blocks n + q.index.val := by
    omega
  have outer : p.range.val = q.range.val := by
    rcases Nat.lt_trichotomy p.range.val q.range.val with l|same|r
    · have := higher l p.index.isLt; omega
    · exact same
    · have := higher r q.index.isLt; omega
  have o : p.offset = q.offset := Fin.ext (by omega)
  rw [outer] at cell
  have i : p.index = q.index := Fin.ext (by omega)
  have g : p.range = q.range := Fin.ext outer
  cases p; cases q
  simp only at i g o
  cases i; cases o; cases g; rfl

theorem fit (n : Nat) (pos : 0 < n) :
    words n < 2^Registers.bits n := by
  have p : Device.limit*n ≤ Registers.ceiling n :=
    (Registers.capacity_room (Eval.byCapacity n pos)).2.1
  apply Nat.lt_of_le_of_lt _ (Registers.binary n)
  simp only [words,Nat.mul_assoc,Registers.span]
  omega

end Layout
end Engine
end Interval.Live
