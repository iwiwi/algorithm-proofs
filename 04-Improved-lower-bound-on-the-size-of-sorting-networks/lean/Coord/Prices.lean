module

public import Coord.Line

/-!
# Prices of variable types

The tilt is stored together with its constant. All entries are natural
numbers. The W surcharge is an upper rounding of 1.92271 − h(.533),
in units of 10⁻⁹. It is tested along with the other inequalities. The
price denoted by `newX` is 2 + h(p) − D(.45+.13p). Thus all deviations
from the concave part are nonnegative.
-/
@[expose] public section
namespace Cells
open SplineCore SplinePotential

def tilt : Nat → Nat
  | 0 => 142281
  | 1 => 140832
  | 2 => 139690
  | 3 => 138621
  | 4 => 137581
  | 5 => 136556
  | 6 => 135536
  | 7 => 134517
  | 8 => 133496
  | 9 => 132471
  | 10 => 131442
  | 11 => 130406
  | 12 => 129365
  | 13 => 128320
  | 14 => 127266
  | 15 => 126209
  | 16 => 125146
  | 17 => 124081
  | 18 => 123013
  | 19 => 121943
  | 20 => 121130
  | 21 => 120317
  | 22 => 119247
  | 23 => 118179
  | 24 => 117114
  | 25 => 116051
  | 26 => 114994
  | 27 => 113940
  | 28 => 112895
  | 29 => 111854
  | 30 => 110818
  | 31 => 109789
  | 32 => 108764
  | 33 => 107743
  | 34 => 106724
  | 35 => 105704
  | 36 => 104679
  | 37 => 103639
  | 38 => 102570
  | 39 => 101428
  | 40 => 99979
  | _ => 0

def tableD : Nat → Nat
  | 0 => 190761
  | 1 => 191359
  | 2 => 191453
  | 3 => 191422
  | 4 => 191282
  | 5 => 191044
  | 6 => 190718
  | 7 => 190309
  | 8 => 189825
  | 9 => 189272
  | 10 => 188652
  | 11 => 187971
  | 12 => 187231
  | 13 => 186435
  | _ => 0

inductive Kind where
  | zero | pool | arbitrary | promoted | cond | newX
  deriving DecidableEq, Repr

namespace Kind

def offset : Kind → Nat
  | .promoted => 533
  | .cond => 450
  | _ => 0

def span : Kind → Nat
  | .promoted => 467
  | .cond => 130
  | _ => 1000

def m : Kind → Nat
  | .arbitrary | .promoted => 40
  | .cond | .newX => 13
  | _ => 1

def weight : Kind → Nat
  | .arbitrary | .promoted => 1
  | .pool | .newX => 2
  | _ => 0

def height : Kind → Nat → Nat
  | .arbitrary, i => tilt i * 10000
  | .promoted, i => tilt i * 10000 + 660494916
  | .cond, i => tableD i * 10000
  | .newX, i => 2000000000 - tableD i * 10000
  | _, _ => 0

def entry (k : Kind) (i : Nat) : Rat := (k.height i : Rat) / 1000000000

def norm (k : Kind) (x : Rat) : Rat := (1000*x - k.offset) / (k.span : Rat)
def coord (k : Kind) (x : Rat) : Rat := (k.m : Rat) * k.norm x

def price (k : Kind) (x : Rat) : Rat :=
  ((k.weight : Rat) / 2) * h (k.norm x) + linear k.entry k.m (k.coord x)

theorem m_pos (k : Kind) : 0 < k.m := by cases k <;> decide
theorem span_pos (k : Kind) : 0 < (k.span : Rat) := by cases k <;> decide
theorem m_bound (k : Kind) : (k.m : Rat) ≤ 40 := by cases k <;> decide
theorem wt_bound (k : Kind) : unit ((k.weight : Rat) / 2) := by
  unfold unit; cases k <;> decide +kernel

private theorem heights (k : Kind) :
    (List.range (k.m+1)).all (fun i => k.height i ≤ 5000000000) = true := by
  cases k <;> decide +kernel

theorem entry_bounds (k : Kind) (i : Nat) (hi : i ≤ k.m) :
    0 ≤ k.entry i ∧ k.entry i ≤ 5 := by
  have h := List.all_eq_true.mp (heights k) i (List.mem_range.mpr (by omega))
  simp only [decide_eq_true_eq] at h
  have h1 := Rat.natCast_le_natCast.mpr h
  have h2 := Rat.natCast_le_natCast.mpr (Nat.zero_le (k.height i))
  unfold entry; exact ⟨by grind,by grind⟩

theorem coord_spec {k : Kind} {x : Rat} (hx : unit (k.norm x)) :
    0 ≤ k.coord x ∧ k.coord x ≤ (k.m : Rat) := by
  have hm : 0 ≤ (k.m : Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le _)
  have h := Rat.mul_le_mul_of_nonneg_left hx.2 hm
  exact ⟨rat_mul_nonneg hm hx.1, by unfold coord; grind⟩

theorem price_bounds {k : Kind} {x : Rat} (hx : unit (k.norm x)) :
    0 ≤ k.price x ∧ k.price x ≤ 69 := by
  have ha := h_nonneg hx.1 hx.2
  have hb := h_le_64 hx.1 hx.2
  have hc := line_bounds k.entry_bounds (pick_spec k.m_pos (coord_spec hx).1 (coord_spec hx).2)
  have hd := Rat.mul_le_mul_of_nonneg_right k.wt_bound.2 ha
  have he := rat_mul_nonneg k.wt_bound.1 ha
  have hf := hx.2
  unfold price linear; exact ⟨by grind, by grind⟩

theorem norm_aff (k : Kind) (x y t : Rat) : k.norm (mix t x y) = mix t (k.norm x) (k.norm y) := by
  have hn : (k.span : Rat) ≠ 0 := by have := k.span_pos; grind
  apply rat_mul_right_cancel hn
  have h1 := Rat.div_mul_cancel (a:=1000*x-k.offset) hn
  have h2 := Rat.div_mul_cancel (a:=1000*y-k.offset) hn
  unfold norm; rw [Rat.div_mul_cancel hn]
  unfold mix; grind

theorem coord_aff (k : Kind) (x y t : Rat) : k.coord (mix t x y) = mix t (k.coord x) (k.coord y) := by
  unfold coord; rw [norm_aff]; unfold mix; grind

private theorem norm_lip (k : Kind) (x y : Rat) :
    (k.norm x - k.norm y).abs ≤ 8 * (x-y).abs := by
  cases k <;> simp only [norm, span, offset, Rat.abs] <;> grind

private theorem lip_combine (p q a b u v m c : Rat)
    (hc : unit c) (hm : 0 ≤ m) (hm' : m ≤ 40)
    (hh : (a-b).abs ≤ 64 * (p-q).abs)
    (hl : (u-v).abs ≤ 5 * (m*p-m*q).abs) :
    (c*a+u-(c*b+v)).abs ≤ 264 * (p-q).abs := by
  have hm1 := Rat.mul_le_mul_of_nonneg_left hm' (Rat.abs_nonneg (x:=p-q))
  have hm2 := rat_mul_nonneg hm (show 0 ≤ (p-q).abs + (p-q) by unfold Rat.abs; grind)
  have hm3 := rat_mul_nonneg hm (show 0 ≤ (p-q).abs - (p-q) by unfold Rat.abs; grind)
  have h1 := Rat.mul_le_mul_of_nonneg_left hh hc.1
  have h2 := Rat.mul_le_mul_of_nonneg_right hc.2 (Rat.abs_nonneg (x:=a-b))
  have h3 := rat_mul_nonneg hc.1 (show 0 ≤ (a-b).abs + (a-b) by unfold Rat.abs; grind)
  have h4 := rat_mul_nonneg hc.1 (show 0 ≤ (a-b).abs - (a-b) by unfold Rat.abs; grind)
  have h5 : (m*p-m*q).abs ≤ 40 * (p-q).abs := by
    unfold Rat.abs; split <;> grind [Rat.abs]
  have h6 : (c*a-c*b).abs ≤ 64 * (p-q).abs := by
    unfold Rat.abs at hh h2 h3 h4 ⊢; grind
  unfold Rat.abs at h5 h6 hl ⊢; grind

theorem price_lip {k : Kind} {x y : Rat} (hx : unit (k.norm x)) (hy : unit (k.norm y)) :
    (k.price x - k.price y).abs ≤ 2112 * (x-y).abs := by
  have hc := linear_lip k.entry_bounds k.m_pos (coord_spec hx).1 (coord_spec hx).2
    (coord_spec hy).1 (coord_spec hy).2
  have hh := h_lipschitz hx.1 hx.2 hy.1 hy.2
  have h1 := lip_combine _ _ _ _ _ _ (k.m : Rat) _ k.wt_bound
    (Rat.natCast_le_natCast.mpr (Nat.zero_le _)) k.m_bound hh hc
  exact Rat.le_trans h1 (by have := k.norm_lip x y; grind)

end Kind
end Cells
