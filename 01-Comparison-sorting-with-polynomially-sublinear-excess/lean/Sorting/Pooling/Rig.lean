module

public import Sorting.Pooling.Across

@[expose] public section

/-!
# Quantitative hypotheses for all six pivot passes
-/

namespace Sorting.Pooling.Gear
open Finset

noncomputable section


open Fold
structure Rig (B h : ℝ) where
  γ : ℝ
  ρ : ℝ
  κ : ℝ
  R : ℕ
  K : ℕ
  H : ℕ
  J : ℕ
  r : ℕ
  k : ℕ
  m : ℕ
  n : Noise h
  G : ℝ
  b : ℝ
  A : ℝ
  X : ℝ
  bp : 0 < B
  tiny : B ≤ 1/10^40
  mp : 0 < m
  kp : 0 < κ
  kt : 2*κ ≤ B/10^27
  gt : γ ≤ 1/10^20
  rg : ρ ≤ γ
  rt : 2*(B/10^26) ≤ ρ
  noise : FullNoise R K n
  radix : R = 2^r
  bins : K = 2^k
  scale : Lines.Scale H J G
  big : 10^30 ≤ G
  many : 1000*G^6 ≤ R
  wide : h ≤ 1/(R:ℝ)
  εp : 0 < b
  fast : b*G^12 ≤ 1
  gap : (γ+B+B/10^27)*R ≤ 1/10000
  hit : 8/G ≤ B/10^27*R
  tilt : 2*10^14*(m:ℝ) ≤ A*R
  pay : B*m ≤ A
  small : 6*A ≤ 1/2
  move : 6*A+1/(K:ℝ) ≤ B/10^26*R
  space : 10*(R:ℝ)*K*B^2 ≤ 1
  load : (10*(R:ℝ)*K)^theta ≤ G
  xp : 0 < X
  short : B*G+X ≤ b*G^2
  long : 2*(b*G^10)+B*G+X ≤ B*m/50000

namespace Rig
variable {B h : ℝ} (r : Rig B h)
def price (_ : Rig B h) := Pair.reward B
theorem price_p : 0 < r.price := by have := r.bp;unfold price Pair.reward;positivity
theorem price_le : r.price ≤ B := by unfold price Pair.reward;linarith only [r.bp]
theorem ap : 0 < r.A := lt_of_lt_of_le (mul_pos r.bp (Nat.cast_pos.mpr r.mp)) r.pay
theorem R_large : 10^25 ≤ (r.R:ℝ) := by
  have h₁ := pow_le_pow_right₀ r.scale.one (show 1 ≤ 6 by decide)
  linarith only [r.big,h₁,r.many]
theorem R_pos : 0 < (r.R:ℝ) := r.noise.rp
theorem K_pos : 0 < (r.K:ℝ) := r.noise.kp
theorem K_one : 1 ≤ (r.K:ℝ) := Nat.one_le_cast.mpr (Nat.cast_pos.mp r.K_pos)
theorem short_slot {z : Span} (hz : (r.R:ℝ)*z.len ≤ 4871/10000) :
    z.len ≤ 1/(r.R:ℝ) ∧ z.len ≤ 1/10^18 := by
  have hh : z.len ≤ 1/(r.R:ℝ) := (le_div_iff₀ r.R_pos).mpr (by linarith only [hz])
  exact ⟨hh,hh.trans (one_div_le_one_div_of_le (by norm_num) (by linarith only [r.R_large]))⟩

variable {z : Span}
theorem ready (hz : z.Within 1) (hl : 1 ≤ 10*(r.R:ℝ)*r.K*z.len) :
    Ready B z ∧ z.fee B theta ≤ lg z.len + B*r.G := by
  have hp := mul_pos (mul_pos (show (0:ℝ)<10 by norm_num) r.R_pos) r.K_pos
  have hh := (mul_le_mul_iff_of_pos_left hp).mp (r.space.trans hl)
  have ht := Real.rpow_le_rpow (one_div_pos.mpr z.pos).le
    ((div_le_iff₀ z.pos).mpr hl) (by norm_num [theta] : 0 ≤ theta)
  have hs : Crown.floorWidth B ≤ B^2 := by
    have he : Pair.margin B ≤ B := by unfold Pair.margin;linarith only [r.bp]
    exact (pow_le_pow_of_le_one (Pair.margin_p r.bp).le
      (he.trans (by linarith only [r.tiny])) (by decide : 2 ≤ 200)).trans
        (pow_le_pow_left₀ (Pair.margin_p r.bp).le he _)
  exact ⟨⟨hz.1,hz.2,by rw [one_mul];exact hs.trans hh⟩,
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (ht.trans r.load) r.bp.le)⟩

end Rig

end
end Sorting.Pooling.Gear
