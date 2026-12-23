module

public import Diameter.Phase.Arithmetic

@[expose] public section

/-!
# Five label requests capture all possible maximizers

The high part of the score first locates an interval on a circle
of circumference P. It can cross the cut at zero.
-/

namespace Diameter.Phase

def color (P b p : Int) := (p % P / (b+1)).toNat

def choose (P b H : Int) (t : Nat) :=
  if t < 3 then color P b (-H) + t else t-3

def requests := [0,1,2,3,4]

variable {P b p H k : Int}

theorem windows (a : 0 ≤ b) (gap : 3*b < P)
    (low : H-2*b ≤ P*k-p) (high : P*k-p ≤ H) :
    ∃ t ∈ requests, color P b p = choose P b H t := by
  have pos : 0 < P := by omega
  have m : 0 < b+1 := by omega
  let x := (-H)%P
  let y := p%P
  let g := H-(P*k-p)
  have gl : 0 ≤ g := by unfold g; omega
  have gu : g ≤ 2*b := by unfold g; omega
  have xl : 0 ≤ x := Int.emod_nonneg _ (by omega)
  have xu : x < P := Int.emod_lt_of_pos _ pos
  have yl : 0 ≤ y := Int.emod_nonneg _ (by omega)
  have e : y = (x+g)%P := by
    have v : p = P*k+(-H+g) := by unfold g; omega
    unfold y
    rw [v,Int.mul_add_emod_self_left,Int.add_emod (-H),Int.emod_eq_of_lt gl (by omega)]
  by_cases w : x+g < P
  · rw [Int.emod_eq_of_lt (by omega) w] at e
    have l : x/(b+1) ≤ y/(b+1) := Int.ediv_le_ediv m (by omega)
    have u : y/(b+1) < x/(b+1)+3 := by
      apply (Int.ediv_lt_iff_lt_mul m).mpr
      have t := Int.emod_lt_of_pos x m
      rw [Int.emod_def] at t
      rw [Int.mul_comm,Int.mul_add,Int.mul_comm (b+1) 3]
      omega
    have v : (y/(b+1)).toNat = (x/(b+1)).toNat ∨
        (y/(b+1)).toNat = (x/(b+1)).toNat+1 ∨
        (y/(b+1)).toNat = (x/(b+1)).toNat+2 := by omega
    rcases v with t|t|t
    · exact ⟨0,by decide,t⟩
    · exact ⟨1,by decide,t⟩
    exact ⟨2,by decide,t⟩
  have v : x+g = x+g-P + P*1 := by omega
  rw [v,Int.add_mul_emod_self_left,Int.emod_eq_of_lt (by omega) (by omega)] at e
  have u : y/(b+1) < 2 := (Int.ediv_lt_iff_lt_mul m).mpr (by omega)
  have j : (y/(b+1)).toNat = 0 ∨ (y/(b+1)).toNat = 1 := by omega
  rcases j with t|t
  · exact ⟨3,by decide,t⟩
  exact ⟨4,by decide,t⟩

def boost (P b p : Int) := -((3*b+1)*(p/P)) - (p%P)%(b+1)

def readout (P b : Int) (c : Nat) (z : Int) :=
  z+(P-(3*b+1))*((z+2*b)/(3*b+1)) - (b+1)*(c : Int)

theorem recover (a : 0 ≤ b) (gap : 3*b < P)
    {e : Int} (l : -b ≤ e) (u : e ≤ b) (p k : Int) :
    readout P b (color P b p) ((3*b+1)*k+e+boost P b p) = P*k+e-p := by
  have v := Int.emod_nonneg p (show P ≠ 0 by omega)
  have w := Int.ediv_nonneg v (show 0 ≤ b+1 by omega)
  have d := Int.emod_nonneg (p%P) (show b+1 ≠ 0 by omega)
  have g := Int.emod_lt_of_pos (p%P) (show 0 < b+1 by omega)
  have q : ((3*b+1)*k+e+boost P b p+2*b)/(3*b+1) = k-p/P := by
    have h : (3*b+1)*k+e+boost P b p+2*b =
        (3*b+1)*(k-p/P) + (e-(p%P)%(b+1)+2*b) := by
      rw [boost,Int.mul_sub]; omega
    rw [h,Int.mul_add_ediv_left _ _ (by omega),
      Int.ediv_eq_zero_of_lt (a:=e-(p%P)%(b+1)+2*b) (by omega) (by omega),Int.add_zero]
  rw [readout,q,color,Int.toNat_of_nonneg w,boost,Int.sub_mul,Int.mul_sub,Int.mul_sub]
  have := Int.emod_add_mul_ediv (p%P) (b+1)
  have := Int.emod_add_mul_ediv p P
  omega

theorem preserve (a : 0 ≤ b) (gap : 3*b < P) (c : Nat) {x y : Int} (h : x ≤ y) :
    readout P b c x ≤ readout P b c y := by
  have t := Int.ediv_le_ediv (show 0 < 3*b+1 by omega) (Int.add_le_add_right h (2*b))
  have w := Int.mul_le_mul_of_nonneg_left t (show 0 ≤ P-(3*b+1) by omega)
  unfold readout; omega

end Diameter.Phase
