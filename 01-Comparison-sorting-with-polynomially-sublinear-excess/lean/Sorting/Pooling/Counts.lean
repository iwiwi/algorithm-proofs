module

public import Sorting.Pooling.Tournament

@[expose] public section

/-!
# Bounding the number of retained tags and buckets
-/

namespace Sorting.Pooling
open Finset

noncomputable section


open Fold Gear
open Tourney (size)
set_option exponentiation.threshold 10000
namespace Growth
variable {B M x : ℝ} {m : ℕ} (t : Growth B M x m)
include t

theorem points : (Fintype.card (Pt (1/x^1030)):ℝ) ≤ x^1031 := by
  have hx := t.xp
  rw [Pt.count,one_div,one_div,inv_inv]
  linarith only [(Nat.ceil_lt_add_one (pow_pos hx 1030).le).le,
    t.gap (by decide : 1030 < 1031),t.many (by decide : 0 < 1030)]

theorem lengths : (Fintype.card (Pt (width (1/x^1030))):ℝ) ≤ x^1031 := by
  apply le_trans _ t.points
  rw [Pt.count,Pt.count]
  have hh := one_div_pos.mpr (pow_pos t.xp 1030)
  exact Nat.cast_le.mpr (Nat.ceil_mono (one_div_le_one_div_of_le hh
    (by unfold width;linarith only [hh])))

theorem buckets : (Fintype.card (Bucket (1/x^1010)):ℝ) ≤ x^1031 := by
  have hx := t.xp
  rw [Fintype.card_fin,one_div,one_div,inv_inv,Nat.cast_add,Nat.cast_one]
  linarith only [Nat.floor_le (pow_pos hx 1010).le,
    t.gap (by decide : 1010 < 1031),t.many (by decide : 0 < 1010)]

theorem indices : (Fintype.card (Index (size (m*192))):ℝ) ≤ x^3000 := by
  rw [Fintype.card_fin]
  exact (Nat.cast_le.mpr (Nat.div_le_self _ 46)).trans
    ((t.dyad 192).le.trans (pow_le_pow_right₀ t.one (by decide)))

theorem points' : (Fintype.card (Pt (1/x^1030)):ℝ) ≤ x^3000 :=
  t.points.trans (pow_le_pow_right₀ t.one (by decide))

theorem pairs : 128*(Fintype.card (Pt (1/x^1030)):ℝ)*Fintype.card (Pt (width (1/x^1030))) ≤
    x^3000 := by
  have hh := mul_le_mul t.points t.lengths (Nat.cast_nonneg _) (pow_pos t.xp 1031).le
  rw [←pow_add,show 1031+1031 = 2062 by rfl] at hh
  linarith only [hh,t.gap (by decide : 2062 < 3000),pow_pos t.xp 2062]

theorem starts : (Fintype.card (Start (1/x^1030)):ℝ) ≤ x^3000 := by
  simp only [Start,Choice,Power,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
    Nat.cast_mul,Nat.cast_ofNat]
  have hh := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card (Pt (1/x^1030))))
    (Nat.cast_nonneg (α := ℝ) (Fintype.card (Pt (width (1/x^1030)))))
  linarith only [hh,t.pairs]

theorem labels {j : ℕ} (hj : j ≤ 6) :
    (Fintype.card (Label (1/x^1030) j):ℝ) ≤ x^3000 := by
  simp only [Label,Tile,Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
  have hh := mul_le_mul_of_nonneg_right (word_bound hj)
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card (Pt (1/x^1030))))
      (Nat.cast_nonneg (α := ℝ) (Fintype.card (Pt (width (1/x^1030))))))
  linarith only [hh,t.pairs]

end Growth

end
end Sorting.Pooling
