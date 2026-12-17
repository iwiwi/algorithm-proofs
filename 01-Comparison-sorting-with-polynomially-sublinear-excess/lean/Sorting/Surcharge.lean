module

public import Sorting.Clip

@[expose] public section

/-!
# The change in the price of a span when it is shortened
-/

namespace Sorting
noncomputable section

def Span.fee (s : Span) (B θ : ℝ) := s.price 1 B θ
def Span.tax (s : Span) (B θ : ℝ) := B*((1/s.len)^θ-1)

variable {B θ e : ℝ} {s y : Span}

theorem Span.fee_eq (s : Span) (B θ : ℝ) : s.fee B θ = lg s.len + B + s.tax B θ := by
  unfold fee price tax;ring

theorem Span.Within.length (h : s.Within 1) : s.len ≤ 1 :=
  (sub_le_self _ h.1).trans h.2

theorem Span.Within.tax_nn (h : s.Within 1) (hb : 0 ≤ B) (ht : 0 ≤ θ) : 0 ≤ s.tax B θ :=
  mul_nonneg hb (sub_nonneg.mpr (Real.one_le_rpow ((one_le_div s.pos).mpr h.length) ht))

theorem Span.Within.base (h : s.Within 1) (hb : 0 ≤ B) (ht : 0 ≤ θ) :
    lg s.len + B ≤ s.fee B θ := by
  rw [Span.fee_eq]
  exact le_add_of_nonneg_right (h.tax_nn hb ht)

theorem Span.Within.inner (h : s.Within 1) (hy : y.Inside s) : y.Within 1 :=
  ⟨h.1.trans hy.1, hy.2.trans h.2⟩

theorem Span.Within.fixed (h : s.Within 1) (hb : 0 ≤ B) (ht : 0 ≤ θ) (hl : θ ≤ 1)
    (he : 1/40000 ≤ s.len) : s.tax B θ ≤ 40000^2 * B * θ := by
  have hh := rpow_gap_le ((one_le_div s.pos).mpr h.length) ht hl
  have hv : 1/s.len ≤ 40000 := (div_le_iff₀ s.pos).mpr (by linarith only [he])
  have hu := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (one_div_nonneg.mpr s.pos.le) hv 2) ht
  unfold Span.tax
  linarith only [mul_le_mul_of_nonneg_left (hh.trans hu) hb]

theorem Span.Within.polynomial {g : ℝ} (h : s.Within 1)
    (hb : 0 ≤ B) (ht : 0 ≤ θ) (hl : θ ≤ 1/24)
    (hg : 1 ≤ g) (he : 1 ≤ g^24*s.len) : s.tax B θ ≤ 24*g^2*B*θ := by
  have hp := one_div_pos.mpr s.pos
  have hg' := zero_lt_one.trans_le hg
  have hh : 1/s.len ≤ g^24 := (div_le_iff₀ s.pos).mpr he
  have hr : (1/s.len)^θ ≤ g := by
    apply (Real.rpow_le_rpow hp.le hh ht).trans
    rw [← Real.rpow_natCast_mul hg'.le]
    apply (Real.rpow_le_rpow_of_exponent_le hg _).trans_eq (Real.rpow_one g)
    norm_num
    linarith only [hl]
  have he' := Real.log_le_log hp hh
  rw [Real.log_pow] at he'
  norm_num only [Nat.cast_ofNat] at he'
  have hc : Real.log (1/s.len) ≤ 24*g := by
    linarith only [he',Real.log_le_sub_one_of_pos hg']
  have hv := mul_le_mul hr (mul_le_mul_of_nonneg_left hc ht)
    (mul_nonneg ht (Real.log_nonneg ((one_le_div s.pos).mpr h.length))) hg'.le
  unfold Span.tax
  linarith only [mul_le_mul_of_nonneg_left ((rpow_gap hp).trans hv) hb]

namespace Jitter

variable {ν v : ℝ} {dir a : Bool} {t : Span}

theorem Cross.charge (h : Cross ν dir s y) (ht : At ν v s t) (a : Bool)
    (hy : y.Within 1) (hB : 0 ≤ B) (hθ : 0 ≤ θ) (hl : θ ≤ 1)
    (he : 10^12*B*θ ≤ ν) :
    (1 + (clip y t a).fee B θ - y.fee B θ)*Real.log 2 ≤
      slope y a*(v-s.mid) + ν*(2*agrees dir a-1)+ν/8 := by
  have hc := h.linear ht a
  rw [add_assoc 1,add_assoc 1] at hc
  have hh := cost_le (d := 1) y.pos (clip y t a).pos (by rw [pow_one];exact hc)
  rw [Nat.cast_one] at hh
  obtain ⟨hi,hw⟩ := h.valid ht.inside a
  have hu := (hy.inner hi).fixed hB hθ hl hw
  have hp := (hy.inner hi).tax_nn hB hθ
  have hv := mul_le_of_le_one_right hp Box.ln2_le
  rw [Span.fee_eq,Span.fee_eq]
  linarith only [hh,hv,hu,he,mul_nonneg hB hθ,
    mul_nonneg (hy.tax_nn hB hθ) (Real.log_pos (by norm_num : (1:ℝ)<2)).le]

end Jitter
end
end Sorting
