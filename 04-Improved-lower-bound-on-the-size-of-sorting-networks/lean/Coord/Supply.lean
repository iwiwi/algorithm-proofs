module

public import Coord.Links
public import Coord.Pieces

/-! # A fixed alphabet and disjoint rows for all random choices -/
@[expose] public section
namespace Coordinated
open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplinePotential Cells

namespace Supply

variable {R : Nat}

def coord (r : Fin 10) (i : Fin R) : Fin (10*R) :=
  ⟨i.val+r.val*R, by
    have h := Nat.mul_le_mul_right R (show r.val ≤ 9 by omega)
    omega⟩

theorem row (r : Fin 10) (i : Fin R) :
    (coord r i).val/R = r.val := by
  have h : 0 < R := by have := i.isLt; omega
  change (i.val+r.val*R)/R = r.val
  rw [Nat.add_mul_div_right _ _ h,Nat.div_eq_of_lt i.isLt,Nat.zero_add]

theorem inj (r : Fin 10) {i j : Fin R} (he : coord r i = coord r j) : i = j := by
  have h := congrArg Fin.val he; simp only [coord] at h; omega

def rate : Nat → Rat
  | 0 => 1/2
  | 1 => 66/1000
  | 2 => 132/1000
  | 3 => 217/467
  | 4 => 67/467
  | 5 => 1-66/1000
  | 6 => 1-132/1000
  | 7 => 1-217/467
  | _ => 1-67/467

def mask (i : Fin (10*R)) : Option Nat :=
  if i.val/R < 9 then some (bucket (rate (i.val/R))) else none

def scope (R k : Nat) : Scope (10*R) := ⟨mask,9*R+k⟩

theorem succ (R k : Nat) : scope R (k+1) = (scope R k).next := by
  simp [scope,Scope.next,Nat.add_assoc]

theorem closed (R k : Nat) : (scope R k).complete := by
  intro i m he
  have h : 0 < R := by have := i.isLt; omega
  simp only [scope,mask] at he ⊢
  split at he
  · next hlt =>
    have := (Nat.div_lt_iff_lt_mul h).mp hlt; omega
  · contradiction

def store (i : Fin R) : Stock (10*R) where
  fresh := coord 9 i
  extra o := coord (if o then 5 else 1) i
  link o := coord (if o then 6 else 2) i
  top o := coord (if o then 7 else 3) i
  lift o := coord (if o then 8 else 4) i

theorem exact_rates (r : Nat) (hr : r < 9) :
    0 < bucket (rate r) ∧ bucket (rate r) < card ∧ exactGrid (rate r) := by
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 := by omega
  unfold exactGrid
  rcases this with h|h|h|h|h|h|h|h|h <;> subst r <;> decide +kernel

theorem coin (r : Fin 10) (i : Fin R) (hr : r.val < 9) (k : Nat) (o : Bool) :
    Coin (scope R k) o (coord r i) (if o then 1-rate r.val else rate r.val) := by
  obtain ⟨h1,h2,h3⟩ := exact_rates r.val hr
  have he : (scope R k).bits (coord r i) = some (bucket (rate r.val)) := by
    simp [scope,mask,row,hr]
  refine ⟨⟨?_,_,he,h1,h2⟩,?_⟩
  · have := Nat.mul_le_mul_right R (show r.val ≤ 8 by omega)
    simp only [scope,coord]; omega
  · unfold exactGrid rounded at h3
    simp only [Switch.bias,he,Option.getD_some,h3]

theorem fair (i : Fin R) (k : Nat) : Fair (scope R k) (coord 0 i) := by
  intro o; have he := coin 0 i (by decide) k o
  have h : (if o then 1-rate (0:Fin 10).val else rate (0:Fin 10).val) = 1/2 := by
    cases o <;> decide +kernel
  rw [h] at he; exact he

theorem stock (i : Fin R) : (store i).Ready (scope R i.val) := by
  refine ⟨⟨?_,?_⟩,closed _ _,?_,?_,?_,?_⟩
  · change i.val+9*R=9*R+i.val; omega
  · simp only [scope,store,mask,row]; rfl
  · intro o
    have h := coin (if o then 5 else 1) i (by cases o <;> decide) i.val o
    have he : (if o then 1-rate (if o then (5:Fin 10) else 1).val
      else rate (if o then (5:Fin 10) else 1).val) = 66/1000 := by cases o <;> decide +kernel
    rw [he] at h; exact h
  · intro o
    have h := coin (if o then 6 else 2) i (by cases o <;> decide) i.val o
    have he : (if o then 1-rate (if o then (6:Fin 10) else 2).val
      else rate (if o then (6:Fin 10) else 2).val) = 132/1000 := by cases o <;> decide +kernel
    rw [he] at h; exact h
  · intro o
    have h := coin (if o then 7 else 3) i (by cases o <;> decide) i.val o
    have he : (if o then 1-rate (if o then (7:Fin 10) else 3).val
      else rate (if o then (7:Fin 10) else 3).val) = 217/467 := by cases o <;> decide +kernel
    rw [he] at h; exact h
  · intro o
    have h := coin (if o then 8 else 4) i (by cases o <;> decide) i.val o
    have he : (if o then 1-rate (if o then (8:Fin 10) else 4).val
      else rate (if o then (8:Fin 10) else 4).val) = 67/467 := by cases o <;> decide +kernel
    rw [he] at h; exact h

end Supply
end Coordinated
