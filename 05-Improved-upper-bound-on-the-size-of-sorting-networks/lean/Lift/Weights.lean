module

public import Lift.Power

/-! # Integer charges for the five history states -/
@[expose] public section
namespace VariableTree
open DarbouxLog SubQuadraticSort SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit


/-- State 2 is the root. The other states come in reflected pairs. -/
inductive History where
  | outerL | innerL | middle | innerR | outerR
  deriving DecidableEq, Repr

def unitBits : Nat := 2^23
def price : Nat := 1720536

namespace History

def lower : History → History
  | .outerL | .innerL => .outerL
  | .middle => .innerL
  | .innerR => .middle
  | .outerR => .innerR

def reflect : History → History
  | .outerL => .outerR
  | .innerL => .innerR
  | .middle => .middle
  | .innerR => .innerL
  | .outerR => .outerL

def upper (h : History) := h.reflect.lower.reflect

def cost : History → Nat
  | .outerL => 654531
  | .innerL => 757399
  | .middle => 860268
  | .innerR => 963137
  | .outerR => 1066005

def weight : History → Rat
  | .outerL => 4323911652122 / 4398046511104
  | .innerL => 4360821545986 / 4398046511104
  | .middle => 1
  | .innerR => 4398046511104 / 4360821545986
  | .outerR => 4398046511104 / 4323911652122

def rho : Rat := 4096270151698 / 4398046511104
def rate (h : History) : Rat := h.weight / rho

theorem reflected (h : History) : h.reflect.weight = 1 / h.weight := by
  cases h <;> decide +kernel

theorem cost_sum (h : History) : h.cost + h.reflect.cost = price := by
  cases h <;> rfl

theorem cost_bounds (h : History) : 524288 ≤ h.cost ∧ h.cost ≤ 2097152 := by
  cases h <;> decide +kernel

theorem positive (h : History) : 0 < h.rate := by cases h <;> decide +kernel

/-- Initial fixed-point mantissas for downward rounding. -/
def start : History → Nat
  | .outerL => 76062041551463594
  | .innerL => 76711324447742454
  | .middle => 77366149770588160
  | .innerR => 78026564831409672
  | .outerR => 78692617345476763

theorem growth (h : History) : (2:Rat)^h.cost ≤ h.rate^unitBits := by
  apply Squaring.check (k:=23) (m:=h.start) (H:=2^56)
  · decide +kernel
  · cases h <;> decide +kernel
  · cases h <;> decide +kernel
  · cases h <;> decide +kernel

end History

def target (R : Nat) := (R+128)*unitBits
def threshold (R : Nat) := 2^(R+128)
def maxCost (R : Nat) := (R+129)*unitBits
def scale (R : Nat) := 16*2^(2*R)

theorem horizon (R : Nat) (hR : 512 ≤ R) : target R ≤ 32*R*524288 := by
  have : unitBits = 8388608 := by decide
  unfold target; rw [this]; omega

theorem more (R : Nat) (q : Nat) (hq : q < target R) (h : History) :
    q+h.cost ≤ maxCost R := by
  have := h.cost_bounds
  have he : unitBits = 8388608 := by decide
  unfold target at hq; unfold maxCost; rw [he] at hq ⊢; omega

theorem cost_step (R q d : Nat) (h : History)
    (hq : q+((d+1)*524288) ≥ target R) :
    q+h.cost+d*524288 ≥ target R := by
  have := h.cost_bounds; omega

end VariableTree
