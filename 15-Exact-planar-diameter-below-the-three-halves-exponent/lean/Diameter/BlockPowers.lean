module

public import Diameter.TerminalPower

@[expose] public section

/-!
# Numeric costs of the two block systems
-/

namespace Diameter.Analysis

open Cuts.Frame

structure Wide (B : Nat) (a : Sizes) : Prop where
  micro : a.micro = B^(7*Q-2*loss B a.W)
  steps : a.steps = B^(148*Q+2*loss B a.W)
  span : a.span = B^(73*Q+Q/2-2*loss B a.W)
  barrier : a.barrier = B^(81*Q+3*Q/4+2*loss B a.W)
  inner : a.inner = B^(15*Q+Q/2+2*loss B a.W)
  weight : Power B a.W weightPower
  threshold : Power B a.D (4720*Q)

structure Narrow (a : Sizes) : Prop where
  micro : a.micro = 1
  steps : a.steps = 1
  span : a.span = 1
  barrier : a.barrier = 1
  inner : a.inner = 1

variable {B k : Nat} {a : Sizes}

namespace Narrow

variable (p : Narrow a)
include p

theorem width : a.T = 1 := by simp [Sizes.T,p.micro,p.steps]
theorem names : a.R = 1 := by simp [Sizes.R,p.width,types]
theorem micro_names : a.L = 1 := by simp [Sizes.L,p.micro,types]
theorem cap : a.C = 0 := by simp [Sizes.C,p.width]
theorem bands : a.scale.bands = 1 := by simp [Scale.bands,Sizes.scale,p.cap,Sizes.innerCap,p.width,Window.binCount]
theorem options : a.scale.options = 3 := by
  simp [Scale.options,Sizes.scale,p.width,p.span,p.barrier,p.inner,p.micro_names]
theorem y : a.Y = 7 := by simp [Sizes.Y,p.names,p.micro_names,p.width,p.bands,p.options]

end Narrow

namespace Wide

variable (p : Wide B a)
include p

theorem width : a.T = B^(155*Q) := by
  rw [Sizes.T,p.micro,p.steps,←Nat.pow_add]
  scale_cases B a.W <;> rfl

variable (b : Base B k)
include b

theorem notOne : a.T ≠ 1 := by
  rw [p.width]
  exact Nat.ne_of_gt (Nat.one_lt_pow (by decide) b.two)

theorem micro_bound : Power B a.micro (7*Q) := by
  rw [p.micro]
  exact Nat.pow_le_pow_right (Nat.lt_of_lt_of_le (by decide) b.two) (Nat.sub_le ..)

theorem gaps : Power B (Opening.Panel.widthFee a) (322*Q+Q/2+100) := by
  power_setup b
  have := p.weight
  unfold Opening.Panel.widthFee
  rw [p.width]
  rank_cost

theorem names : Power B a.R (1434*Q) := by
  power_setup b
  rw [Sizes.R,types,ite_eq_right (p.notOne b)]
  have := p.gaps b
  unfold Opening.Panel.widthFee at this
  have : Power B a.T (155*Q) := Nat.le_of_eq p.width
  unfold profiles Profiles.length
  rank_cost

theorem micro_names : Power B a.L (66*Q+Q/16) := by
  power_setup b
  rw [Sizes.L,types]
  split
  · rank_cost
  unfold profiles Profiles.length
  rw [p.micro]
  by_cases w : a.W ≤ B^shortPower
  · have good : Power B a.W shortPower := w
    simp only [loss,jump,ite_eq_left w]
    rank_cost
  by_cases v : a.W ≤ B^mediumPower
  · have good : Power B a.W mediumPower := v
    simp only [loss,jump,ite_eq_right w,ite_eq_left v]
    rank_cost
  have := p.weight
  simp only [loss,jump,ite_eq_right w,ite_eq_right v]
  rank_cost

theorem cap : Power B a.C (229*Q+5*Q/8+4*loss B a.W) := by
  power_setup b
  rw [Sizes.C,ite_eq_right (p.notOne b),p.span,p.width]
  by_cases w : a.W ≤ B^shortPower
  · have good : Power B a.W shortPower := w
    simp only [loss,jump,ite_eq_left w]
    rank_cost
  by_cases v : a.W ≤ B^mediumPower
  · have good : Power B a.W mediumPower := v
    simp only [loss,jump,ite_eq_right w,ite_eq_left v]
    rank_cost
  have := p.weight
  simp only [loss,jump,ite_eq_right w,ite_eq_right v]
  rank_cost

theorem innerCap : Power B a.innerCap (163*Q+Q/4+4*loss B a.W) := by
  power_setup b
  rw [Sizes.innerCap,ite_eq_right (p.notOne b),p.micro,p.width]
  by_cases w : a.W ≤ B^shortPower
  · have good : Power B a.W shortPower := w
    simp only [loss,jump,ite_eq_left w]
    rank_cost
  by_cases v : a.W ≤ B^mediumPower
  · have good : Power B a.W mediumPower := v
    simp only [loss,jump,ite_eq_right w,ite_eq_left v]
    rank_cost
  have := p.weight
  simp only [loss,jump,ite_eq_right w,ite_eq_right v]
  rank_cost

theorem bands : Power B a.scale.bands (148*Q+2*loss B a.W) := by
  power_setup b
  have := p.cap b
  have := p.innerCap b
  dsimp only [Scale.bands,Sizes.scale,Window.binCount]
  rw [p.barrier,p.inner]
  scale_cases B a.W <;> rank_cost

theorem options : Power B a.scale.options (81*Q+3*Q/4+2*loss B a.W+100) := by
  power_setup b
  have := p.micro_names b
  dsimp only [Scale.options,Sizes.scale]
  rw [p.width,p.barrier,p.span,p.inner]
  scale_cases B a.W <;> rank_cost

theorem y : Power B a.Y (1436*Q) := by
  power_setup b
  have := p.names b
  have := p.micro_names b
  have := p.bands b
  have := p.options b
  rw [Sizes.Y,p.width]
  scale_cases B a.W <;> rank_cost

end Wide

end Diameter.Analysis
