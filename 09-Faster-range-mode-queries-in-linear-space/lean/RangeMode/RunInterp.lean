module

public import RangeMode.RunRoots

@[expose] public section

namespace RangeMode.Run.Roots
open Euclid

def prod (r : Nat) : Nat → Int
  | 0 => 1
  | i+1 => prod r i * val r i i

def exclude (r s : Nat) : Nat → Int
  | 0 => 1
  | i+1 => if i = s then exclude r s i else exclude r s i * val r i i

theorem prod_ne (r n : Nat) : prod r n ≠ 0 := by
  induction n with
  | zero => simp [prod]
  | succ i ih => exact Int.mul_ne_zero ih (self _ _)

theorem prod_rest (r s n : Nat) :
    prod r n = if s < n then exclude r s n * val r s s else exclude r s n := by
  induction n with
  | zero => simp [prod,exclude]
  | succ i ih =>
    rw [prod,ih,exclude]
    by_cases he : s = i
    · subst s; simp
    · rw [ite_eq_right (Ne.symm he)]
      by_cases hl : s < i
      · rw [ite_eq_left hl,ite_eq_left (by omega),Int.mul_right_comm]
      · rw [ite_eq_right hl,ite_eq_right (by omega)]

def factor (r t s : Nat) := coeff s r t * exclude r s r

theorem unit {r x y : Nat} (hx : x+y < r) {s : Nat} (hs : s < r) :
    sumI (r+1) (fun t => point (t*x) * point (t*y) * factor r t s) =
    if x+y = s then prod r r else 0 := by
  have hv : sumI (r+1) (fun t => point (t*x) * point (t*y) * factor r t s) =
      exclude r s r * val r s (x+y) := by
    rw [val,← sum_scale]; apply sumI_congr
    intro t _
    rw [Nat.mul_add,point_mul,factor]; ac_rfl
  rw [hv]
  split
  · rename_i h
    rw [h,prod_rest r s r,ite_eq_left hs]
  · rename_i h
    rw [other hx h,Int.mul_zero]

def transform (r t : Nat) (u : VectorI) :=
  sumI r (fun s => factor r t s * u s)

theorem interpolate {r x y : Nat} (hx : x+y < r) (u : VectorI) :
    sumI (r+1) (fun t => point (t*x) * point (t*y) * transform r t u) =
    prod r r * u (x+y) := by
  simp only [transform,← sum_scale]
  rw [sum_flip]
  apply Eq.trans _ (sum_single hx (prod r r * u (x+y)))
  apply sumI_congr; intro s hs
  simp only [← Int.mul_assoc,sum_times,unit hx hs]
  split
  · rename_i h; rw [h]
  · simp

end RangeMode.Run.Roots
