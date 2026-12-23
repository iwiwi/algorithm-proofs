module

public import Convolution.Probe
public import Convolution.Cover.Profile

@[expose] public section
set_option autoImplicit false

/-! Positive weights on individual prefix coordinates. For the left
records the two bits are the donor left bit and the complement of the
receiver union bit. For the moving term they describe a donor and a
receiver with the same right bit. -/

namespace MSSC

structure Factors where
  left : Nat
  right : Nat
  absent : Nat
  first : Nat
  second : Nat

def Bias.leftFactors (j : Bias) : Factors :=
  ⟨j.U*1000000,1000000*1000000,1000000*j.V,j.U*j.V,1000000*1000000⟩

def Bias.R (j : Bias) := 1000000-2*j.Q
def Bias.T (j : Bias) := 1000000-j.P

def Bias.pairFactors (j : Bias) : Factors :=
  ⟨j.R*j.P^2,j.Q*1000000^2,j.R*j.T^2,j.R*j.P*j.T,j.R*j.P*j.T⟩

namespace Factors

def off (v : Factors) := v.left + v.right + v.absent
def on (v : Factors) := v.first + v.second
def gross (v : Factors) := v.off + v.on
def weight (v : Factors) (a b c : Nat) := v.left^a * v.right^b * v.absent^c
def volume (v : Factors) (D : Mask) := v.off^(D.length-pop D) * v.on^pop D

end Factors

/-- A displaced bit also allows the common right bit to be set. -/
def Bias.moveFactors (j : Bias) : Factors :=
  {j.pairFactors with second := j.pairFactors.second + j.pairFactors.right}

theorem Band.left_pos (j : Band) :
    0 < j.bias.leftFactors.left ∧ 0 < j.bias.leftFactors.right ∧ 0 < j.bias.leftFactors.absent := by
  cases j <;> decide

theorem Band.move_pos (j : Band) :
    0 < j.bias.moveFactors.left ∧ 0 < j.bias.moveFactors.right ∧ 0 < j.bias.moveFactors.absent := by
  cases j <;> decide

end MSSC
