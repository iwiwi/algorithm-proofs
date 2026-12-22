module
public import Planar.QFields

@[expose] public section

namespace Planar.RExtension
open Planar.QCircuit Planar.QCircuit.Layout

variable {V D F : Type} {A : Layout V D} {face : D → F} {n h f pad cap : Nat}
   {w : D → Nat} {δ : V → V → Nat} {x y : V} {d : D}

structure Sign (A : Layout V D) where
  val : D → Int
  anti : A.Anti val
  unit : ∀ e, -1 ≤ val e ∧ val e ≤ 1

noncomputable def cut (G : A.Sphere face n h f) (s t : F) : Sign A :=
  ⟨crossing G s t,crossing_anti G s t,crossing_unit G s t⟩

def radix (pad h : Nat) := pad*(2*h+1)+1

theorem radix_gt (pad h : Nat) : pad < radix pad h := by
  unfold radix
  rw [Nat.mul_add,Nat.mul_one];omega

variable (c : A.Code pad cap) (h : Nat) (r : Sign A)

def signal (d : D) := (radix pad h:Int)*c.signal d + (pad:Int)*r.val d

theorem lifted (d : D) :
    -(↑(pad*radix pad h):Int) < signal c h r d ∧
      signal c h r d < (pad*radix pad h:Nat) := by
  let B := (radix pad h:Int)
  have big : (pad:Int) < B := by unfold B; exact_mod_cast radix_gt pad h
  have a : 1-(pad:Int) ≤ c.signal d := by have := c.bounded d;omega
  have b : c.signal d ≤ (pad:Int)-1 := by have := c.bounded d;omega
  have u := Int.mul_le_mul_of_nonneg_left a (by omega : 0 ≤ B)
  have v := Int.mul_le_mul_of_nonneg_left b (by omega : 0 ≤ B)
  have lo := Int.mul_le_mul_of_nonneg_left (r.unit d).1 (by omega : 0 ≤ (pad:Int))
  have hi := Int.mul_le_mul_of_nonneg_left (r.unit d).2 (by omega : 0 ≤ (pad:Int))
  change -((pad*radix pad h:Nat):Int) < B*c.signal d + (pad:Int)*r.val d ∧
    B*c.signal d + (pad:Int)*r.val d < ((pad*radix pad h:Nat):Int)
  rw [Int.natCast_mul,Int.mul_comm (pad:Int) B]
  rw [Int.mul_sub,Int.mul_one] at u v
  rw [Int.mul_neg,Int.mul_one] at lo
  rw [Int.mul_one] at hi
  omega

theorem congruent (d : D) : (pad:Int) ∣ signal c h r d - c.signal d := by
  refine ⟨((2*h+1:Nat):Int)*c.signal d+r.val d,?_⟩
  unfold signal radix
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_one]
  grind

theorem generic : A.Generic (pad*radix pad h) (signal c h r) := by
  constructor
  · intro d
    rw [signal,signal,c.clean.1 d,r.anti d,Int.mul_neg,Int.mul_neg]
    omega
  · intro u
    obtain ⟨T,t⟩ := c.clean.2 u
    refine ⟨T,fun d v => t d ?_⟩
    unfold Flat at *
    have a : (pad:Int) ∣ signal c h r d - A.grad u d :=
      Int.dvd_trans (by rw [Int.natCast_mul]; exact Int.dvd_mul_right ..) v
    have d₁ := Int.dvd_sub a (congruent c h r d)
    rwa [show signal c h r d - A.grad u d - (signal c h r d - c.signal d) = c.signal d - A.grad u d by omega] at d₁

def grow : A.Code (pad*radix pad h) cap :=
  ⟨signal c h r,Nat.mul_pos c.pos (Nat.lt_trans c.pos (radix_gt _ _)),
      lifted c h r,generic c h r⟩

theorem low (d : D) : (c.low d:Int) = (pad:Int)+c.signal d := by
  have := c.bounded d; unfold Code.low; omega

theorem raised (w : D → Nat) (d : D) :
    ((grow c h r).weight w d:Int) =
      (radix pad h:Int)*(c.weight w d:Int) + (pad:Int)*r.val d := by
  simp only [Code.weight,Int.natCast_add,Int.natCast_mul,low,Code.scale]
  change _ + (_ + signal c h r d) = _
  unfold signal
  grind

end Planar.RExtension
