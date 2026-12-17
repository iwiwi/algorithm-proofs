module

public import Sorting.Fund

@[expose] public section

/-!
# Precision bounds for sharing a pivot

Use 2^76 D^12 coarse slots. The factor 2^76 makes the alignment
and tilt errors small enough even for the cheaper direction.
-/

namespace Sorting.Fixed.Region
noncomputable section
open Stock Jitter

variable {x b B q : ℝ} {R K m : ℕ} (h : Region x b B)
include h

theorem rule_big : 10^25 ≤ x := le_trans (by norm_num) h.big
theorem rule_scale : 100000 ≤ x := le_trans (by norm_num) h.rule_big

theorem tilt :
    6*(20000*x^11/(2^76*x^12)) + 1/x^2 ≤ 1/x := by
  have hp := h.pos
  have he : 6*(20000*x^11/(2^76*x^12)) ≤ 1/(2*x) := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [pow_nonneg hp.le 12]
  have hf : 1/x^2 ≤ 1/(2*x) := one_div_le_one_div_of_le (by positivity)
    (by linarith only [h.gap (i := 1) (j := 2) (by decide),hp])
  rw [div_mul_eq_div_div (1:ℝ) 2 x] at he hf
  exact (add_le_add he hf).trans_eq (by ring)

theorem tilt_small : 6*(20000*x^11/(2^76*x^12)) ≤ 1/2 := by
  have hh : 1/x ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num) h.big)
  linarith only [h.tilt,hh,show (0:ℝ) ≤ 1/x^2 by positivity]

theorem error (dir : Bool) :
    (6*(20000*x^11/(2^76*x^12))+1/x^2)/(2^76*x^12) ≤ (9/4)*b*src dir/10000000 := by
  have hp := h.pos
  apply h.precision
  have hh : 1/x ≤ 8/x := div_le_div_of_nonneg_right (by norm_num) hp.le
  apply (div_le_div_of_nonneg_right (h.tilt.trans hh) (by positivity)).trans
  linarith only [h.off,h.hp]

theorem r_big : 1000000 ≤ 2^76*x^12 := by
  linarith only [h.many (i := 12) (by decide)]

theorem star (dir : Bool) (hr : (R:ℝ) = 2^76*x^12) (hk : (K:ℝ) = x^2)
    (hm : (m:ℝ) = x^11) (hl : (9/4)*b*src dir ≤ q) (hu : q ≤ b) :
    Rules R K m x b B theta ((9/4)*b*src dir) q := by
  have hx := h.pos
  have hb := h.hp
  refine ⟨h.rule_scale,hb,?_,h.bp.le,tp.le,ts,mul_pos (by positivity) (src_p dir),
    hl,hu,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (h.scale (by decide)).trans (by norm_num)
  · linarith only [h.tax,mul_le_mul_of_nonneg_left (src_bound dir).1 hb.le,hb]
  · rw [hr];exact h.r_big
  · exact Nat.cast_pos (α := ℝ) |>.mp (hk.symm ▸ pow_pos hx 2 : 0 < (K:ℝ))
  · rw [hr,hk]
    linarith only [h.gap (i := 14) (j := 24) (by decide),pow_nonneg hx.le 14]
  · rw [hr];exact h.coarse
  · rw [hm];exact h.charge dir
  · rw [amplitude,hr,hm];exact h.tilt_small
  · rw [amplitude,hr,hm,hk];exact h.error dir

theorem sufficient_length : 1000*x^6 ≤ 2^76*x^12 := by
  linarith only [h.gap (i := 6) (j := 12) (by decide),pow_nonneg h.pos.le 6]

theorem gran : 4*(20*(100000*x^13)) ≤ (2^76*x^12)*x^2 := by
  linarith only [h.gap (i := 13) (j := 14) (by decide),pow_nonneg h.pos.le 13]

end
end Sorting.Fixed.Region
