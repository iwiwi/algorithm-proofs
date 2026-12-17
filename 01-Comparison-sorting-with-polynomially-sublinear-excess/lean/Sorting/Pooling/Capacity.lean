module

public import Sorting.Pooling.Granularity

@[expose] public section

/-!
# Slack for the fine search and the cost of the two possible slot widths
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

theorem tilt_small : 2*10^14*x^450 ≤ 1/x^500*x^990 := by
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (pow_pos t.xp _),mul_assoc,←pow_add]
  linarith only [t.gap (by decide : 450+500 < 990),pow_pos t.xp (450+500)]

theorem pay_small : B*x^450 ≤ 1/x^500 := by
  rw [le_div_iff₀ (pow_pos t.xp _),mul_assoc,←pow_add]
  exact (t.small (by decide)).trans (by norm_num)

theorem move_small : 6*(1/x^500)+1/x^25 ≤ B/10^26*x^990 := by
  linarith only [t.inv_gap (by decide : 25 < 500),t.down (by decide : 1005 < 25+990),
    one_div_pos.mpr (pow_pos t.xp 500)]

theorem space_bound : 10*x^990*x^25*B^2 ≤ 1 := by
  have ht := pow_le_pow_left₀ (mul_nonneg t.bp.le (pow_nonneg t.xp.le _))
    (t.small (by decide : 600 < 1000)) 2
  rw [mul_pow,←pow_mul] at ht
  rw [mul_assoc 10,←pow_add]
  change 10*x^1015*B^2 ≤ 1
  change B^2*x^1200 ≤ (1/10^40)^2 at ht
  have he : x^1015 ≤ x^1200 := pow_le_pow_right₀ t.one (by decide)
  linarith only [ht,mul_le_mul_of_nonneg_left he (sq_nonneg B)]

theorem load_bound : (10*x^990*x^25)^theta ≤ x^16 := by
  have he : 10*x^990*x^25 ≤ x^1024 := by
    rw [mul_assoc,←pow_add]
    linarith only [t.gap (by decide : 990+25 < 1024),pow_pos t.xp (990+25)]
  have := t.xp
  apply (Real.rpow_le_rpow (by positivity) he (by norm_num [theta] : 0 ≤ theta)).trans
  rw [←Real.rpow_natCast_mul t.xp.le,←Real.rpow_natCast x 16]
  exact Real.rpow_le_rpow_of_exponent_le t.one (by norm_num [theta])

theorem short_bound : B*x^16+B*x^110 ≤ B*x^112*(x^16)^2 := by
  rw [←pow_mul,mul_assoc,←pow_add,←mul_add]
  apply mul_le_mul_of_nonneg_left _ t.bp.le
  change x^16+x^110 ≤ x^144
  linarith only [t.gap (by decide : 110 < 144),
    pow_le_pow_right₀ t.one (by decide : (16:ℕ) ≤ 110),pow_pos t.xp 110]

theorem long_bound :
    2*(B*x^112*(x^16)^10)+B*x^16+B*x^110 ≤ B*x^450/50000 := by
  rw [←pow_mul,mul_assoc B,←pow_add]
  change 2*(B*x^272)+B*x^16+B*x^110 ≤ _
  have he : 2*x^272+x^16+x^110 ≤ x^450/50000 := by
    linarith only [t.gap (by decide : 272 < 450),
      pow_le_pow_right₀ t.one (by decide : 110 ≤ 272),
      pow_le_pow_right₀ t.one (by decide : 16 ≤ 272),
      pow_pos t.xp (272)]
  linarith only [mul_le_mul_of_nonneg_left he t.bp.le]

theorem span_small : (1/x^995+B+B/10^27)*x^990 ≤ 1/10000 := by
  linarith only [t.up (by decide : 990 < 995),t.small (by decide : 990 < 1000)]

end Growth

end
end Sorting.Pooling
