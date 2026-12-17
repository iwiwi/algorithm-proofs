module

public import Sorting.Reserve
public import Sorting.Span

@[expose] public section

/-!
# Turning logarithmic width losses into reserve bounds
-/

namespace Sorting.Tourney
noncomputable section

def M : ℝ := 180
def C : ℝ := 1 + 1/512
def spanLoss (j d : ℕ) := M * (((j:ℝ)+d)/8+1)

theorem Mpos : 0 < M := by norm_num [M]
theorem Cp : 0 < C := by norm_num [C]
theorem logC : 1/513 ≤ Real.log C := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr Cp)
  rw [Real.log_inv] at h
  norm_num [C] at h ⊢
  linarith only [h]

theorem slow (n : ℕ) : ((n:ℝ)/8+1) * C^(n+1) ≤ (8/5)*Box.ratio^n := by
  induction n with
  | zero => norm_num [C]
  | succ n ih =>
    have he : C^(n+1) ≤ C*Box.ratio^n := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Cp.le (by norm_num [C,Box.ratio]) _) Cp.le
    have ha : C*(8/5) + C*C/8 ≤ (8/5)*Box.ratio := by norm_num [C,Box.ratio]
    have hb := mul_le_mul_of_nonneg_right ha (pow_nonneg Box.ratio_pos.le n)
    rw [Nat.cast_succ,pow_succ C (n+1),pow_succ Box.ratio]
    linarith only [mul_le_mul_of_nonneg_left ih Cp.le,mul_le_mul_of_nonneg_left he Cp.le,hb]

variable {j d : ℕ} {θ x a : ℝ}

theorem small_growth (ht : 0 ≤ θ) (hs : θ*H ≤ 1) (hx : 0 < x) (ha : 1 ≤ a)
    (h : a*lg x ≤ spanLoss j d) :
    a*(x^θ-1) ≤ K*θ*t j*Box.ratio^d := by
  have hn : 0 ≤ ((j:ℝ)+d)/8+1 := by positivity
  have hn' : 0 ≤ (j:ℝ)+d+1 := by positivity
  have hl : a * Real.log x ≤ M*(((j:ℝ)+d)/8+1) := by
    have hh := mul_le_mul_of_nonneg_right h (Real.log_pos (by norm_num : (1:ℝ)<2)).le
    rw [mul_assoc a,lg,Real.logb,div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne'] at hh
    exact hh.trans (mul_le_of_le_one_right (mul_nonneg Mpos.le hn) Box.ln2_le)
  have hx' : Real.log x ≤ M*(((j:ℝ)+d)/8+1) := by
    rcases le_total 0 (Real.log x) with he|he
    · exact (le_mul_of_one_le_left he ha).trans hl
    · exact he.trans (mul_nonneg Mpos.le hn)
  have hc : x^θ ≤ C^(j+d+1) := by
    rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hx _) (pow_pos Cp _),Real.log_rpow hx,
      Real.log_pow]
    push_cast
    have hθ : θ*M ≤ Real.log C := by
      unfold M
      unfold H at hs
      linarith only [hs,logC]
    linarith only [mul_le_mul_of_nonneg_right hθ hn',mul_le_mul_of_nonneg_left hx' ht,
      mul_nonneg (mul_nonneg ht Mpos.le) (show 0 ≤ (j:ℝ)+d by positivity)]
  have hgap := mul_le_mul_of_nonneg_left (rpow_gap hx (θ := θ)) (zero_le_one.trans ha)
  have hp := mul_le_mul_of_nonneg_left hl (mul_nonneg ht (Real.rpow_pos_of_pos hx θ).le)
  have hC := mul_le_mul_of_nonneg_left hc (mul_nonneg (mul_nonneg ht Mpos.le) hn)
  have hlim := slow (j+d)
  rw [Nat.cast_add,pow_add Box.ratio] at hlim
  have hr : Box.ratio^j ≤ t j := pow_le_pow_left₀ Box.ratio_pos.le (by norm_num [Box.ratio]) _
  have he := mul_le_mul_of_nonneg_left hlim (mul_nonneg ht Mpos.le)
  have hu : M * (8/5) * Box.ratio^j ≤ K * t j :=
    mul_le_mul (by norm_num [M,K]) hr (pow_nonneg Box.ratio_pos.le j) Kpos.le
  have hv := mul_le_mul_of_nonneg_right hu (mul_nonneg ht (pow_nonneg Box.ratio_pos.le d))
  linarith only [hgap,hp,hC,he,hv]

/-- The two old and four new lengths are measured in the same physical
units. Use the sharper alternative for a narrow carried maximum. -/
structure Shrink (j d : ℕ) (u w x y s t : ℝ) : Prop where
  px : 0 < x
  py : 0 < y
  ps : 0 < s
  pt : 0 < t
  lx : x ≤ u
  ly : y ≤ u
  cap1 : (2:ℝ)^j * lg (u/x) ≤ spanLoss j d
  cap2 : (2:ℝ)^j * lg (u/y) ≤ spanLoss j d
  width1 : lg (u/s) ≤ spanLoss j d ∨ lg (w/s) ≤ spanLoss 0 d
  width2 : lg (u/t) ≤ spanLoss j d

def factor (L θ u : ℝ) := (L/u)^θ

variable {u w y s z L : ℝ}

theorem factor_pos (hL : 0 < L) (hu : 0 < u) (θ : ℝ) : 0 < factor L θ u :=
  Real.rpow_pos_of_pos (div_pos hL hu) _

theorem factor_anti (ht : 0 ≤ θ) (hL : 0 < L) (hx : 0 < x) (he : x ≤ u) :
    factor L θ u ≤ factor L θ x :=
  Real.rpow_le_rpow (div_pos hL (hx.trans_le he)).le
    (div_le_div_of_nonneg_left hL.le hx he) ht

theorem factor_gap (ht : 0 ≤ θ) (hs : θ*H ≤ 1) (hL : 0 < L) (hu : 0 < u) (hx : 0 < x)
    (ha : 1 ≤ a) (h : a*lg (u/x) ≤ spanLoss j d) :
    a*(factor L θ x - factor L θ u) ≤ K*θ*t j*Box.ratio^d*factor L θ u := by
  have he : factor L θ x = (u/x)^θ * factor L θ u := by
    unfold factor
    rw [← Real.mul_rpow (div_pos hu hx).le (div_pos hL hu).le]
    congr 1
    field_simp
  rw [he]
  linarith only [mul_le_mul_of_nonneg_right (small_growth ht hs (div_pos hu hx) ha h)
    (factor_pos hL hu θ).le]

theorem Shrink.growth (h : Shrink j d u w x y s z) (ht : 0 ≤ θ) (hs : θ*H ≤ 1)
    (hL : 0 < L) (hw : 0 < w) (hwu : w ≤ u) :
    Growth θ j d (factor L θ u) (factor L θ w) (factor L θ x) (factor L θ y)
      (factor L θ s) (factor L θ z) := by
  have hu := hw.trans_le hwu
  have ha : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  have hv := sub_nonneg.mpr (factor_anti ht hL hw hwu)
  have hr := pow_nonneg Box.ratio_pos.le d
  refine ⟨factor_anti ht hL h.px h.lx,factor_anti ht hL h.py h.ly,
    factor_gap ht hs hL hu h.px ha h.cap1,factor_gap ht hs hL hu h.py ha h.cap2,?_,?_⟩
  · rcases h.width1 with h₁|h₁
    · have hg := factor_gap ht hs hL hu h.ps (le_refl 1) (j := j) (d := d) (by rwa [one_mul])
      rw [one_mul] at hg
      exact hg.trans (le_add_of_nonneg_right
        (mul_nonneg (add_nonneg zero_le_one (mul_nonneg ξpos.le hr)) hv))
    · have hg := factor_gap ht hs hL hw h.ps (le_refl 1) (j := 0) (d := d) (by rwa [one_mul])
      simp only [t,pow_zero,one_mul,mul_one] at hg
      have hξ : K*θ ≤ ξ := by unfold K ξ;unfold H at hs;linarith only [hs]
      have h₁' := mul_le_mul_of_nonneg_right hξ (mul_nonneg hr hv)
      have h₂' := mul_le_mul_of_nonneg_right (t_one j)
        (mul_nonneg (mul_nonneg (mul_nonneg Kpos.le ht) hr) (factor_pos hL hu θ).le)
      linarith only [hg,h₁',h₂']
  · have hg := factor_gap ht hs hL hu h.pt (le_refl 1) (j := j) (d := d)
      (by rw [one_mul]; exact h.width2)
    rwa [one_mul] at hg

end
end Sorting.Tourney

namespace Sorting.Tourney
noncomputable section

theorem root_price {θ L u w : ℝ} {j : ℕ} (ht : 0 ≤ θ) (hs : θ*H ≤ 1)
    (hL : 0 < L) (hu : 0 < u) (hw : 0 < w) (huL : u ≤ L)
    (hc : (2:ℝ)^j * lg (L/u) ≤ spanLoss j 0) (hm : lg (L/w) ≤ spanLoss j 0) :
    W θ j (factor L θ u) (factor L θ w) ≤
      (2:ℝ)^j + (H+3*K)*θ*(2:ℝ)^j := by
  have ha := factor_gap ht hs hL hL hu
    (show 1 ≤ (2:ℝ)^j by exact one_le_pow₀ (by norm_num)) hc
  have hb := factor_gap ht hs hL hL hw (le_refl 1) (j := j) (d := 0) (by rwa [one_mul])
  have he : factor L θ L = 1 := by simp [factor,div_self hL.ne']
  have hu' := factor_anti ht hL hu huL
  rw [he] at hu'
  rw [he,pow_zero,mul_one,mul_one] at ha
  rw [he,one_mul,pow_zero,mul_one,mul_one] at hb
  have hc' := mul_le_mul_of_nonneg_right (mass_le hs j) (sub_nonneg.mpr hu')
  have hm' : mass θ j ≤ (2:ℝ)^j + θ*H*(2:ℝ)^j := by
    rw [mass]
    linarith only [mul_nonneg (mul_nonneg ht Hpos.le) (r_pos j).le]
  have hd := mul_le_mul_of_nonneg_left ((sub_le_sub le_rfl hu' :
    factor L θ w-factor L θ u ≤ factor L θ w-1).trans hb) (e_pos j).le
  have hg := mul_le_mul_of_nonneg_left ((et_le j).trans (r_le j)) (mul_nonneg Kpos.le ht)
  have hg' := mul_le_mul_of_nonneg_left ((t_le j).trans (r_le j)) (mul_nonneg Kpos.le ht)
  rw [W]
  linarith only [ha,hc',hm',hd,hg,hg']

end
end Sorting.Tourney
