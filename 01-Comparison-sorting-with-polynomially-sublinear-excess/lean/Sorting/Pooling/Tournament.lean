module

public import Sorting.Pooling.Precision

@[expose] public section

/-!
# Discharging the endpoint hypotheses for all three kinds of tournament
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

theorem bank_request :
    Crown.Fits (bank t.slot_count) B 1 (B*x^80) (1/x^180) (m*550) := by
  have hp := one_div_pos.mpr (pow_pos t.xp 180)
  refine t.request _ (by decide : 80+1+180 < 1000) (by decide)
    (mul_pos t.bp (pow_pos t.xp _)) le_rfl le_rfl
    ((t.inv_small (by decide)).trans (by norm_num)) (by norm_num) le_rfl
    (by rw [sub_self,abs_zero];exact hp.le) ?_ ?_
  · intro i _
    change 2*(pitch i+Gear.gap (size (m*192))-pitch i) ≤ _
    rw [Gear.gap,t.dyad,←div_div]
    have he : 1/x^192 ≤ 1/x^180 := one_div_le_one_div_of_le
      (pow_pos t.xp _) (pow_le_pow_right₀ t.one (by decide))
    rw [div_right_comm]
    linarith only [he,hp]
  · exact fun i _ => le_trans (by norm_num) (pitch_bounds t.slot_count i).1

variable {Z : ℝ} (s : Setup Z (1/x^1030))
theorem paid : 0 < Pair.reward B := by
  have := t.bp
  unfold Pair.reward
  positivity

theorem pay_le : Pair.reward B ≤ B*x^0 := by
  unfold Pair.reward
  rw [pow_zero]
  linarith only [t.bp]

theorem first_request :
    Crown.Fits s.outer B 1 (Pair.reward B) (1/x^998) (m*550) := by
  have hp := one_div_pos.mpr (pow_pos t.xp 998)
  refine t.request _ (by decide : 0+1+998 < 1000) (by decide) t.paid t.pay_le le_rfl
    ((t.inv_small (by decide)).trans (by norm_num)) (by norm_num) le_rfl
    (by rw [sub_self,abs_zero];exact hp.le) ?_ ?_
  · intro i _
    change 2*(i.x+1/x^1030-i.x) ≤ _
    linarith only [t.inv_gap (by decide : 998 < 1030),s.hp]
  · exact fun i hi => le_trans (by norm_num) (s.outer_ok.mp hi).1

theorem reverse :
    Reverse s B (Pair.reward B) (1/x^998) (1/x^1010) M (x^1000) (m*550) := by
  have hp := one_div_pos.mpr (pow_pos t.xp 998)
  have hs := t.inv_small (by decide : 0 < 998)
  refine ⟨t.bp,t.paid,hs.trans (by norm_num),one_div_pos.mpr (pow_pos t.xp _),
    t.mp.le,pow_pos t.xp _,?_⟩
  intro v hv L hl
  have hh := abs_le.mp hl
  refine t.request _ (by decide : 0+1+998 < 1000) (by decide) t.paid t.pay_le
    (by linarith only [hp]) (by linarith only [hs])
    (by linarith only [hh.1,hv.1,hs]) (by linarith only [hh.2,hv.2,hs]) hl ?_ ?_
  · intro i _
    change 2*(Fold.right i-left i) ≤ _
    unfold Fold.right left width
    linarith only [mul_le_mul_of_nonneg_right (bins_le i.2.1) s.hp.le,
      t.inv_gap (by decide : 998 < 1030),s.hp,
      mul_le_mul_of_nonneg_left hv.1 hp.le]
  · intro i hi
    exact (mem_filter.mp ((s.inner_ok hv).mp hi).2.1).2

theorem divide : Divide B (Pair.reward B) (1/x^998) (1/x^995) M (x^1000) := by
  have he : Pair.reward B ≤ B := by simpa using t.pay_le
  refine ⟨t.bp,t.tiny,t.paid,he.trans t.half,(t.inv_small (by decide)).trans (by norm_num),
    ?_,t.mp.le,pow_pos t.xp _⟩
  have ht : B ≤ 1/x^998 := (le_div_iff₀ (pow_pos t.xp _)).mpr
    ((t.small (by decide)).trans (by norm_num))
  linarith only [he,ht,t.inv_gap (by decide : 995 < 998),t.bp]

end Growth

end
end Sorting.Pooling
