module

public import Sorting.Pooling.Exponents

@[expose] public section

/-!
# Concrete precision for the fine lattice, pair matching and pivot speeds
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

theorem setup {L T : ℝ} (a : Base L B T) : Setup (64*T) (1/x^1030) := by
  have := t.xp
  exact ⟨⟨by linarith only [a.lo],by linarith only [a.hi]⟩,
    by positivity,(t.inv_small (by decide)).trans (by norm_num)⟩

theorem pair {L T : ℝ} (a : Base L B T) :
    Pairing L B T (1/x^1030) (1/x^1006) (B/10^24) := by
  have ht : 1/10^13 ≤ T := by linarith only [a.lo]
  have hp := Pair.tilt_p a.bp
  have hu : B/8 ≤ Pair.tilt B := by
    unfold Pair.tilt
    linarith only [mul_le_mul_of_nonneg_right ln2_half a.bp.le]
  have he : Pair.tilt B ≤ 1/1000 := by
    unfold Pair.tilt
    linarith only [t.tiny,mul_le_mul_of_nonneg_right log_two a.bp.le]
  have := t.xp
  refine ⟨⟨t.setup a,hp,he,by positivity,(t.inv_small (by decide)).trans (by norm_num),?_⟩,a,?_⟩
  · unfold width
    linarith only [t.inv_gap (by decide : 1006 < 1030),
      mul_le_mul_of_nonneg_right ht (one_div_pos.mpr (pow_pos t.xp 1006)).le,
      one_div_pos.mpr (pow_pos t.xp 1006)]
  · have h₁ := mul_le_mul_of_nonneg_left (t.inv (by decide : 1005 < 1006))
      ((by norm_num : (0:ℝ) ≤ 1/10^13).trans ht)
    linarith only [h₁,mul_le_mul_of_nonneg_right ht a.bp.le,a.bp,
      mul_le_mul_of_nonneg_right hu ((by norm_num : (0:ℝ) ≤ 1/10^13).trans ht)]

theorem samples : ∃ n : Noise (1/x^1030), FullNoise (size (m*990)) (size (m*25)) n := by
  apply ample
  · rw [t.dyad];exact le_trans (by norm_num) (t.many (by decide))
  · exact t.dyad_p _
  · have := t.xp;unfold width;positivity
  · rw [t.dyad,t.dyad,←pow_add,width]
    linarith only [t.up (by decide : 990+25 < 1030)]

theorem slot_scale : Lines.Scale (size (m*192)) (size (m*176)) (x^16) := by
  refine ⟨le_trans (by norm_num) (t.many (by decide)),?_,?_⟩
  · rw [t.dyad,←pow_mul]
  · rw [t.dyad,←pow_mul]

theorem slot_count : 100000 ≤ size (m*192) := by
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [t.dyad]
  norm_num
  exact le_trans (by norm_num) (t.many (by decide))

theorem slot_fine : 6*(1/x^180) ≤ 1/(x^16)^10 := by
  rw [←pow_mul]
  linarith only [t.inv_gap (by decide : 16*10 < 180),one_div_pos.mpr (pow_pos t.xp 180)]

end Growth

end
end Sorting.Pooling
