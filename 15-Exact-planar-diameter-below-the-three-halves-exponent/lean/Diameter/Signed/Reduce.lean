module

public import Diameter.Signed.Direct

@[expose] public section

/-!
# Exact reduction to bounded nonnegative darts and a target offset
-/

namespace Diameter.Signed

open Planar.QCircuit Planar.Credit Meter

open Price Analysis Multiple

variable {X Y F : Type} {A : Layout X Y} {face : Y → F} {n h f k B W M : Nat}
  {w : Y → Int} {x y : X} {c : Int} {H : Graph X} {δ : X → X → Int}

def normalize (I : Index X n) (x : X) (a : Array Int) (v : X) :=
  Slots.atKey I a v - Slots.atKey I a x

def FeasibleData (A : Layout X Y) (I : Index X n) (w : Y → Int) (a : Array Int) :=
  Feasible (network A w) (Slots.atKey I a)

theorem normalized {I : Index X n} {a : Array Int} (f : FeasibleData A I w a) (x : X) :
    Feasible (network A w) (normalize I x a) := by
  intro i j c h
  have g := f i j c h
  unfold normalize;omega

structure Reduction (A : Layout X Y) (w : Y → Int) (D : Graph X) (W n : Nat) : Prop where
  sub : ∀ x y c, D x y c → network A w x y c
  real : Simulates D (network A w) id
  trips : Trips A D W
  full : Reaches D
  safe : Safe D
  small : ∀ x y c, D x y c → c ≤ (↑(n*n) : Int)

variable {p : X → Int} {a : Array Int} {I : Index X n}

/-- The lower clamp allows the search program to be called without
a proof about an earlier computed value. On promised inputs it is idle. -/
def trim (A : Layout X Y) (w : Y → Int) (p : X → Int) (W : Nat) (d : Y) :=
  max 0 (cheap A w p W d)

theorem lo (A : Layout X Y) (w : Y → Int) (p : X → Int) (W : Nat) (d : Y) :
    0 ≤ trim A w p W d := Int.le_max_left ..

theorem hi (A : Layout X Y) (w : Y → Int) (p : X → Int) (W : Nat) (d : Y) :
    trim A w p W d ≤ (W : Int) := by
  unfold trim cheap; omega

theorem restored (z : Reduction A w H W n) (t : Feasible (network A w) p)
    (d : Realizes (network A (trim A w p W)) δ) :
    Realizes H (fun x y => δ x y+p x-p y) := by
  have h : trim A w p W = cheap A w p W :=
    funext fun x => Int.max_eq_right (cheap_bounds t W x).1
  rw [h] at d
  exact unclip z.real z.sub z.trips t d

theorem original_safe (z : Reduction A w H W n) : Safe (network A w) :=
  no_negative z.safe z.real

end Diameter.Signed
