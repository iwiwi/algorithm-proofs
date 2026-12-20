module

public import Coord.Relations

/-!
# Parameters of the local rules

All marginal probabilities of low promises refer to their complemented
presentation. For X the argument of the credit is the probability of
the older bit. For W it is the guard probability, clamped below at s.
-/
@[expose] public section
namespace Coordinated
open Cells SplineCore SplinePotential

def V : Rat := 7113/5000
def g : Rat := 467/1000
def s : Rat := 533/1000

inductive Simple where
  | H | T | R | C | K
  deriving DecidableEq, Repr

namespace Simple

def deg : Simple → Rat
  | .K => 3
  | .C => 2
  | _ => 1

def bias : Simple → Rat
  | .H => g
  | .K => 3/4
  | _ => s

def price : Simple → Rat
  | .H => 192271/100000
  | .T => 192255/100000
  | .R => 189200/100000
  | .C => 258310/100000
  | .K => 333548/100000

def t : Simple → Rat
  | .H => 750/1000
  | .T | .R => 767/1000
  | .C => 832/1000
  | .K => 900/1000

def low : Simple → Rat
  | .H | .C => 256/1000
  | .R => 284/1000
  | .K => 270/1000
  | .T => 0

def high : Simple → Rat
  | .H => 475/1000
  | .R => 378/1000
  | .C => 558/1000
  | .K => 420/1000
  | .T => 0

def degreeOne : Simple → Bool
  | .H | .T | .R => true
  | _ => false

def target (j : Simple) (fresh : Bool) : Rat :=
  if fresh && j.degreeOne then 742/1000 else j.t

def a (j : Simple) (fresh : Bool) := (j.target fresh - j.bias)/(1-j.bias)

theorem params (j : Simple) (f : Bool) :
    unit j.bias ∧ 0 < j.bias ∧ j.bias < 1 ∧ 1 ≤ j.deg ∧ j.deg ≤ 3 ∧
    0 ≤ j.price ∧ j.price ≤ 4 ∧ 0 ≤ j.low ∧ j.low ≤ j.high ∧ j.high ≤ 1 ∧
    3/8 ≤ j.a f ∧ j.a f ≤ 1 ∧ (f = false → 1/2 ≤ j.a f) ∧
    j.bias + j.a f * (1 - j.bias) = j.target f := by
  unfold unit
  cases j <;> cases f <;> decide +kernel

theorem one {j : Simple} (h : j.degreeOne = true) :
    j.deg = 1 ∧ j.price ≤ H.price ∧ j.bias ≤ s := by
  cases j <;> try cases h
  all_goals decide +kernel

end Simple

inductive Role where
  | simple (j : Simple)
  | A | W | X
  deriving DecidableEq, Repr

def G := Kind.arbitrary.price
def Q := Kind.promoted.price
def Dp := Kind.cond.price
def condBias (p : Rat) : Rat := (450+130*p)/1000

namespace Role

def deg : Role → Rat
  | .simple j => j.deg
  | .W => 2
  | _ => 1

def credit (r : Role) (p : Rat) : Rat :=
  match r with
  | .simple j => j.price
  | .A => G p
  | .W => Q (max s p)
  | .X => Dp (condBias p)

/-- In a local check with a restored law this is the actual guard mean. -/
def prob (r : Role) (p : Rat) : Rat :=
  match r with
  | .simple j => j.bias
  | .X => condBias p
  | _ => p

theorem deg_bounds (r : Role) : 1 ≤ r.deg ∧ r.deg ≤ 3 := by
  cases r with
  | simple j => cases j <;> decide +kernel
  | _ => decide +kernel

theorem certG {p : Rat} (hp : unit p) : unit (Kind.arbitrary.norm p) := by
  simp only [Kind.norm,Kind.span,Kind.offset]; unfold unit at *; grind

theorem certQ {p : Rat} (hp : unit p) : unit (Kind.promoted.norm (max s p)) := by
  simp only [Kind.norm,Kind.span,Kind.offset,Rat.max_def,s]
  unfold unit at *; grind

theorem certD {p : Rat} (hp : unit p) : unit (Kind.cond.norm (condBias p)) := by
  simp only [Kind.norm,Kind.span,Kind.offset,condBias]; unfold unit at *; grind

theorem credit_bounds (r : Role) {p : Rat} (hp : unit p) :
    0 ≤ r.credit p ∧ r.credit p ≤ 69 := by
  cases r with
  | simple j => change 0 ≤ j.price ∧ j.price ≤ 69; cases j <;> decide +kernel
  | A => exact Kind.price_bounds (certG hp)
  | W => exact Kind.price_bounds (certQ hp)
  | X => exact Kind.price_bounds (certD hp)

theorem credit_lip (r : Role) {p q : Rat} (hp : unit p) (hq : unit q) :
    (r.credit p-r.credit q).abs ≤ 2112*(p-q).abs := by
  cases r with
  | simple j => simp only [credit,Rat.sub_self,Rat.abs_zero]; have := Rat.abs_nonneg (x:=p-q); grind
  | A => exact Kind.price_lip (certG hp) (certG hq)
  | W =>
    apply Rat.le_trans (Kind.price_lip (certQ hp) (certQ hq))
    rw [Rat.max_def,Rat.max_def]; unfold Rat.abs; grind
  | X =>
    apply Rat.le_trans (Kind.price_lip (certD hp) (certD hq))
    unfold condBias Rat.abs; grind

def aug (r : Role) (fresh : Bool) : Rat :=
  match r with
  | .simple j => j.a fresh
  | .A => 57164/100000
  | _ => 1/2

def assigned (r : Role) (fresh : Bool) (p : Rat) :=
  r.prob p + r.aug fresh * (1-r.prob p)

theorem range_aug (r : Role) (fresh : Bool) :
    3/8 ≤ r.aug fresh ∧ r.aug fresh ≤ 1 ∧ (fresh = false → 1/2 ≤ r.aug fresh) := by
  cases r with
  | simple j => cases j <;> cases fresh <;> decide +kernel
  | _ => cases fresh <;> decide +kernel

end Role

end Coordinated
