module

public import Diameter.Phase.Colors
public import Diameter.Phase.Optimize

@[expose] public section

/-!
# Separating an empty color from every nonempty color

The price can be negative. We use Euclidean quotients in both the
encoding and the final readout, including for negative scores.
-/

namespace Diameter.Phase

open Planar.QCircuit Planar.Credit Meter

open Analysis Multiple Signed Price Average

variable {X : Type} {δ K L : X → X → Int} {p : X → Int}
    {n : Nat} {P b : Int}

def mask (n : Nat) := 10*size n+1

def colored (n : Nat) (P b : Int) (p H : X → Int) (t : Nat) : Reward X :=
  ⟨1,fun y => boost P b (p y),fun y => color P b (p y),
    fun x => choose P b (H x) t,mask n⟩

def decode (n : Nat) (P b : Int) (c : Nat) (z : Int) :=
  if z < -3*(size n : Int) then -(size n : Int) else readout P b c z

theorem scores (a : 0 ≤ b) (gap : 3*b < P) (u : P ≤ (size n : Int))
    {v : Int} (pv : v.natAbs ≤ size n) :
    -3*(size n : Int) ≤ boost P b v ∧ boost P b v ≤ 3*(size n : Int) ∧
      color P b v ≤ size n := by
  have i := Int.emod_nonneg v (show P ≠ 0 by omega)
  have j := Int.emod_lt_of_pos v (show 0 < P by omega)
  have k := Int.emod_add_mul_ediv v P
  have l := Int.emod_nonneg (v%P) (show b+1 ≠ 0 by omega)
  have g := Int.emod_lt_of_pos (v%P) (show 0 < b+1 by omega)
  have := Int.ediv_le_self (b+1) i
  unfold boost color
  by_cases h : 0 ≤ v / P
  · have := Int.mul_le_mul_of_nonneg_right (show 3*b+1 ≤ P by omega) h
    have := Int.mul_nonneg (show 0 ≤ 3*b+1 by omega) h
    omega
  have m : 0 ≤ -(v/P) := by omega
  have y := Int.mul_le_mul_of_nonneg_right (show 3*b+1 ≤ P by omega) m
  have z := Int.mul_nonneg (show 0 ≤ 3*b+1 by omega) m
  rw [Int.mul_neg,Int.mul_neg] at y
  rw [Int.mul_neg] at z
  omega

structure Range (δ : X → X → Int) (p : X → Int) (n : Nat) (P : Int) : Prop where
  period : P ≤ (size n : Int)
  price : ∀ y, (p y).natAbs ≤ size n
  diag : ∀ x, δ x x = 0
  small : ∀ x y, slack δ p x y ≤ (universal n : Int)
  pos : ∀ x y, 0 ≤ slack δ p x y

variable (t : Aligned δ p P b K L) (h : Range δ p n P)
    {H : X → Int} {j : Nat} {u : X → Int}

include t h

theorem colored_bounds (H : X → Int) (j : Nat) :
    (colored n P b p H j).Bounds (allowance n) := by
  have f (y) := scores t.pos t.gap h.period (h.price y)
  refine ⟨Nat.succ_le_succ (Nat.zero_le _),fun y => ?_,fun y => ?_,fun y => ?_⟩
  · have := f y
    unfold colored allowance; dsimp only; omega
  · have := f y
    unfold colored allowance; dsimp only; unfold mask; omega
  exact Nat.le_trans (f y).2.2 (by unfold allowance;omega)

def raw (b P : Int) (p : X → Int) (K L : X → X → Int) (x y : X) :=
  short b K L x y + boost P b (p y)

theorem score_range (x y : X) :
    -3*(size n : Int) ≤ raw b P p K L x y ∧ raw b P p K L x y ≤ 5*(size n : Int) := by
  have f := scores t.pos t.gap h.period (h.price y)
  have d := (contract t.pos t.gap (h.pos x y) (t.direct x y) (t.low x y) (t.high x y)).2
  have g : slack δ p x y ≤ (↑(2*size n) : Int) := h.small x y
  unfold raw short; omega

variable (m : Maxima (short b K L) (colored n P b p H j) u)

omit h in
theorem same_color (x y : X) (eq : color P b (p y) = choose P b (H x) j) :
    readout P b (choose P b (H x) j) (raw b P p K L x y) = slack δ p x y - p y := by
  rw [← eq,t.direct]
  unfold raw short
  have g := recover t.pos t.gap (t.low x y) (t.high x y) (p y) (K x y)
  omega

include m

theorem matched (x y : X) (eq : color P b (p y) = choose P b (H x) j) :
    slack δ p x y - p y ≤ decode n P b (choose P b (H x) j) (u x) := by
  have v : raw b P p K L x y ≤ u x := by
    refine (m x _).mpr ⟨y,?_⟩
    simp only [raw,Reward.discount,colored,eq,ite_true,Int.sub_zero,Int.le_refl]
  have lo := (score_range t h x y).1
  rw [decode,ite_eq_right (by omega),← same_color t x y eq]
  exact preserve t.pos t.gap _ v

theorem genuine (x : X) :
    ∃ y, decode n P b (choose P b (H x) j) (u x) ≤ slack δ p x y - p y := by
  rw [decode]
  split
  · refine ⟨x,?_⟩
    have := h.price x
    rw [slack,h.diag]
    omega
  next hi =>
    obtain ⟨y,e⟩ := (m x _).mp (Int.le_refl (u x))
    refine ⟨y,?_⟩
    change u x ≤ raw b P p K L x y -
      (if color P b (p y) = choose P b (H x) j then 0 else (mask n : Int)) at e
    split at e
    next eq =>
      rw [← same_color t x y eq]
      exact preserve t.pos t.gap _ (by omega)
    have := (score_range t h x y).2
    unfold mask at e; omega

end Diameter.Phase
