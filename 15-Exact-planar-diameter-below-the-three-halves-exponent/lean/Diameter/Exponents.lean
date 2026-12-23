module

public import Diameter.Powers

@[expose] public section

/-!
# Exponent ledger

One unit of the diagram parameter is Q units of the common power
bound. The spare units pay for polylogarithmic factors and every
fixed additive term. The count E corresponds to the input length.
-/

namespace Diameter.Analysis

abbrev Q : Nat := 4194304
abbrev E : Nat := 6400*Q
abbrev half : Nat := 3200*Q
abbrev outer : Nat := E+half-14*Q
abbrev lastParent : Nat := half+4*Q
abbrev firstSize : Nat := E-8*Q
abbrev tiny : Nat := 14*Q
abbrev high : Nat := 3196
abbrev low : Nat := 1602

/-- The same program selects the more aggressive grouping for small
lengths. It skips up to two levels in the ordering of boundary savings as the costs grow. -/
abbrev shortPower := Q+Q/64
abbrev mediumPower := 6*Q+Q/4+1
abbrev weightPower := 12*Q+Q/2+1

def jump (B W : Nat) := if W ≤ B^shortPower then 0 else if W ≤ B^mediumPower then 1 else 2
abbrev loss (B W : Nat) := jump B W * Q
abbrev firstLevel (B W : Nat) := high+jump B W
abbrev radiusPower (B W : Nat) := 30*Q+11*(loss B W/2)

theorem regimes (B W : Nat) : jump B W = 0 ∨ jump B W = 1 ∨ jump B W = 2 := by
  by_cases p : W ≤ B^shortPower <;> by_cases q : W ≤ B^mediumPower <;> simp [jump,p,q]

theorem firstBound (B W : Nat) : firstLevel B W ≤ high+2 := by
  unfold firstLevel
  rcases regimes B W with e|e|e <;> rw [e] <;> decide

theorem firstFloor (B W : Nat) : low ≤ firstLevel B W :=
  Nat.le_trans (by decide : low ≤ high) (Nat.le_add_right ..)

def roof (B : Nat) := 1152921504606846976 ≤ B

structure Base (B k : Nat) : Prop where
  big : roof B
  small : k ≤ B

variable {B k n d x y : Nat}

theorem Base.two (p : Base B k) : 2 ≤ B := Nat.le_trans (by decide) p.big
theorem Base.lit (p : Base B k) : 1024 ≤ B := Nat.le_trans (by decide) p.big
theorem Base.bits (p : Base B k) : Power B k 1 := Power.cap p.small
theorem Base.factor (p : Base B k) : Power B (Growth.base k) 2 :=
  p.bits.add (Power.cap p.lit) p.two

theorem Base.terms (p : Base B k) (a : Power B x d) (h : d ≤ E+half) :
    Power B (depth x) 3 := a.steps (Nat.le_trans h (Nat.le_trans (by decide) p.big)) p.two

end Diameter.Analysis

syntax "scale_cases " term:max term:max : tactic
macro_rules
  | `(tactic| scale_cases $b $w) =>
  `(tactic| (
    rcases Diameter.Analysis.regimes $b $w with jumpEq|jumpEq|jumpEq <;>
    simp only [Diameter.Analysis.radiusPower,Diameter.Analysis.firstLevel,
      Diameter.Analysis.loss,jumpEq] at *))

syntax "power_setup " ident : tactic
macro_rules
  | `(tactic| power_setup $h:ident) =>
  `(tactic| (
    have huge : 1152921504606846976 ≤ _ := Diameter.Analysis.Base.big $h
    have bin := Diameter.Analysis.Base.two $h
    have lit := Diameter.Analysis.Base.lit $h
    have bits := Diameter.Analysis.Base.bits $h
    have eqE : Diameter.Analysis.E = 26843545600 := rfl
    have eqQ : Diameter.Analysis.Q = 4194304 := rfl
    have eqH : Diameter.Analysis.half = 13421772800 := rfl
    have poly := Diameter.Analysis.Base.factor $h))

namespace Diameter.Analysis

variable {B k n d x y : Nat} (b : Base B k)
include b

theorem rank_examples (hn : Power B n E) (hx : Power B x (16*Q))
    (hy : Power B y (E-32*Q+200)) :
    Power B (Tiny.ranksCost n k x y) (E+300) := by
  power_setup b
  unfold Tiny.ranksCost Scatter.fee Enumeration.fee
  rank_cost

theorem rank_names (hn : Power B n E) (hx : Power B x (16*Q)) :
    Power B (Names.fee n x (Names.plainCost x 12) 12 n k) (E+17*Q) := by
  power_setup b
  unfold Names.fee Names.plainCost Names.perRep Runs.bill Sort.budget
  rank_cost

end Diameter.Analysis
