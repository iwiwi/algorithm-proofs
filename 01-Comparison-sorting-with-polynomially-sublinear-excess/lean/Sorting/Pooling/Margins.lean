module

public import Sorting.Pooling.Counts

@[expose] public section

/-!
# Rounding allowances for all the output sets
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

theorem group_size : (size (m*450):ℝ) ≤ x^550 := by
  rw [t.dyad]
  exact pow_le_pow_right₀ t.one (by decide)

theorem price_bound : Pair.reward B ≤ B*x^80 :=
  t.pay_le.trans (t.room' _ (by decide))

theorem margin {i : ℕ} (hi : i < 7000) : 2*x^i ≤ M/10^10 := by
  linarith only [t.enough hi,pow_pos t.xp i]

theorem thin {D : Type} [Fintype D] (hd : (Fintype.card D:ℝ) ≤ x^3000)
    {u : ℕ} (hu : (u:ℝ) ≤ x^550) : Thin M (1/x^1010) u D := by
  have hv := pow_le_pow_left₀ (Nat.cast_nonneg _) t.buckets 2
  have hs := mul_le_mul hd hv (sq_nonneg _) (pow_pos t.xp _).le
  have hh := mul_le_mul hs hu (Nat.cast_nonneg _)
    (mul_nonneg (pow_pos t.xp _).le (sq_nonneg _))
  rw [←pow_mul,←pow_add,←pow_add] at hh
  exact hh.trans ((le_trans (by linarith only [pow_pos t.xp 5612] : x^5612 ≤ 2*x^5612)
    (t.margin (by decide : 5612 < 7000))))

theorem allowance {D : Type} [Fintype D] (hd : (Fintype.card D:ℝ) ≤ x^3000)
    {u a : ℝ} (hu : u ≤ x^550) (hun : 0 ≤ u) (ha : a ≤ B*x^80) :
    Allowance B M (x^1000) a u D := by
  have hh := mul_le_mul ha hu hun (mul_pos t.bp (pow_pos t.xp _)).le
  rw [mul_assoc,←pow_add] at hh
  have hx := t.xp
  have hp := t.bp
  constructor
  · apply hh.trans
    linarith only [mul_le_mul_of_nonneg_left (t.enough (by decide : 630 < 7000)) hp.le,
      mul_pos hp (pow_pos hx 630)]
  · rw [div_le_iff₀ (pow_pos hx _)]
    apply hh.trans
    change B*x^630 ≤ _
    linarith only [mul_le_mul_of_nonneg_left (t.gap (by decide : 630 < 1000)) hp.le,
      mul_pos hp (pow_pos hx 630)]
  · have ht : (Fintype.card D:ℝ)*(x^1000/2)+Fintype.card D ≤ x^3000*(2*x^1000) := by
      have he := mul_le_mul_of_nonneg_right hd (pow_pos hx 1000).le
      have hc := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 1000) t.one)
        (Nat.cast_nonneg (α := ℝ) (Fintype.card D))
      linarith only [he,hc,Nat.cast_nonneg (α := ℝ) (Fintype.card D)]
    apply (mul_le_mul ha ht (by positivity) (by positivity)).trans
    rw [show B*x^80*(x^3000*(2*x^1000)) = B*(2*x^4080) by ring]
    linarith only [mul_le_mul_of_nonneg_left (t.margin (by decide : 4080 < 7000)) hp.le,t.mp,
      mul_pos hp t.mp]

end Growth

end
end Sorting.Pooling
