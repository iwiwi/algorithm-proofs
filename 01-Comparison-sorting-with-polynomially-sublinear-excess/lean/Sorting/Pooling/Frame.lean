module

public import Sorting.Pooling.Capital

@[expose] public section

/-!
# Parameters for using a local round and a logarithmic mesh
-/

namespace Sorting.Pooling
open Finset

noncomputable section

structure Frame where
  c : Params
  θ : ℝ
  b : ℝ
  G : ℕ
  J : ℕ
  H : ℕ
  X : ℝ
  m : ℕ
  w : ℝ
  cut : ℝ
  Z : ℝ
  θp : 0 < θ
  bp : 0 < b
  b1 : b ≤ 1
  zp : 0 < Z
  X5 : 5 ≤ X
  gp : 0 < (G:ℝ)
  h1 : 1 ≤ (H:ℝ)
  logsize : X*lg G ≤ J
  w_big : (m:ℝ)+1 ≤ w
  w_min : c.minLength ≤ w
  enough : 1/(c.rate*min ((Z/((G:ℝ)*w))^θ) b)^c.p ≤ (H:ℝ)
  decrease : 2*(5/X) ≤ c.gain * (c.rate*min ((Z/((G:ℝ)*w))^θ) b)
  margin : 1/X ≤ c.rate*min ((Z/((G:ℝ)*w))^θ) b
  output : X*w*H ≤ cut
  cn : cut < (G:ℝ)*w
  floor : 1 ≤ tangent b ((Z/cut)^θ)
  solve : ContinuousRound c θ b

namespace Frame
variable (s : Frame) {L D : ℝ}

def N := (s.G:ℝ)*s.w
def unit := 5/s.X
def base (L : ℝ) := (s.Z/L)^s.θ
def B (L : ℝ) := min (s.base L) s.b
def value (L : ℝ) := tangent s.b (s.base L)
def credit (L : ℝ) := s.value L - s.B L

theorem X1 : 1 ≤ s.X := by linarith only [s.X5]
theorem Xp : 0 < s.X := zero_lt_one.trans_le s.X1
theorem wt : 1 ≤ s.w := by linarith only [s.w_big,Nat.cast_nonneg (α := ℝ) s.m]
theorem wp : 0 < s.w := zero_lt_one.trans_le s.wt
theorem up : 0 < s.unit := div_pos (by norm_num) s.Xp
theorem u1 : s.unit ≤ 1 := (div_le_one s.Xp).mpr s.X5
theorem xw : s.w ≤ s.X*s.w := le_mul_of_one_le_left s.wp.le s.X1
theorem xwc : s.X*s.w ≤ s.cut :=
  (le_mul_of_one_le_right (mul_pos s.Xp s.wp).le s.h1).trans s.output
theorem wc : s.w ≤ s.cut := s.xw.trans s.xwc
theorem cp : 0 < s.cut := s.wp.trans_le s.wc
theorem np : 0 < s.N := s.cp.trans s.cn
theorem base_p (hl : 0 < L) : 0 < s.base L := Real.rpow_pos_of_pos (div_pos s.zp hl) _
theorem base_anti (hl : 0 < L) (h : L ≤ D) : s.base D ≤ s.base L :=
  Real.rpow_le_rpow (div_nonneg s.zp.le (hl.le.trans h))
    (div_le_div_of_nonneg_left s.zp.le hl h) s.θp.le
theorem Bp (hl : 0 < L) : 0 < s.B L := lt_min (s.base_p hl) s.bp
theorem B1 (L : ℝ) : s.B L ≤ 1 := (min_le_right _ _).trans s.b1
theorem credit_nn (L : ℝ) : 0 ≤ s.credit L := sub_nonneg.mpr (tan_min s.bp _)
theorem pos (hl : 0 < L) : 0 < s.value L := (s.Bp hl).trans_le (tan_min s.bp _)
theorem anti (hl : 0 < L) (h : L ≤ D) : s.value D ≤ s.value L :=
  tan_mono s.bp (s.base_anti hl h)
theorem finish (hL : 0 < L) (h : L ≤ s.cut) : 1 ≤ s.value L := s.floor.trans (s.anti hL h)

theorem supports (hd : 0 < D) (hl : D ≤ L) :
    s.value D ≤ s.B L * (L/D)^s.θ + s.credit L := by
  have hp := hd.trans_le hl
  have hm : s.base D = s.base L*(L/D)^s.θ := by
    unfold base
    rw [← Real.mul_rpow (div_pos s.zp hp).le (div_pos hp hd).le,
      div_mul_div_cancel₀ hp.ne']
  rw [value,hm]
  exact tan_step s.bp (s.base_p hp) (Real.one_le_rpow ((one_le_div hd).mpr hl) s.θp.le)

theorem least (hl : 0 < L) (hn : L ≤ s.N) : s.c.rate*s.B s.N ≤ s.c.rate*s.B L :=
  mul_le_mul_of_nonneg_left (min_le_min (s.base_anti hl hn) le_rfl) s.c.rate_pos.le
theorem ample (hl : 0 < L) (hn : L ≤ s.N) : 1/(s.c.rate*s.B L)^s.c.p ≤ (s.H:ℝ) :=
  (one_div_le_one_div_of_le (pow_pos (mul_pos s.c.rate_pos (s.Bp s.np)) _)
    (pow_le_pow_left₀ (mul_pos s.c.rate_pos (s.Bp s.np)).le (s.least hl hn) _)).trans s.enough
theorem progress (hl : 0 < L) (hn : L ≤ s.N) :
    2*s.unit ≤ s.c.gain * (s.c.rate*s.B L) :=
  s.decrease.trans (mul_le_mul_of_nonneg_left (s.least hl hn) s.c.gain_pos.le)

theorem wide {z : Ticket} (hl : s.cut ≤ L) (hn : L ≤ s.N)
    (hz : z.Valid L (s.c.rate*s.B L) s.c.p) : s.X*s.w ≤ z.len := by
  have hp := mul_pos s.c.rate_pos (s.Bp (s.cp.trans_le hl))
  have he := (div_le_iff₀ (pow_pos hp _)).mp (s.ample (s.cp.trans_le hl) hn)
  apply le_trans _ hz.2.2.1
  calc
    _ ≤ s.X*s.w*((s.H:ℝ)*(s.c.rate*s.B L)^s.c.p) := le_mul_of_one_le_right
      (mul_pos s.Xp s.wp).le he
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (s.output.trans hl) (pow_nonneg hp.le _)

theorem marked {z : Ticket} {k : ℕ} (hl : s.cut ≤ L) (hn : L ≤ s.N)
    (hz : z.Valid L (s.c.rate*s.B L) s.c.p) (hk : z.mark = some k) :
    z.len + s.m + 1 ≤ (2:ℝ)^k := by
  have hp := mul_pos s.c.rate_pos (s.Bp (s.cp.trans_le hl))
  have hd := s.wide hl hn hz
  have he := hz.2.2.2 k hk
  have hpow : (0:ℝ) < 2^k := by positivity
  have hlow : s.X*s.w ≤ (2:ℝ)^k := by nlinarith
  have hw : s.w ≤ (s.c.rate*s.B L) * (2:ℝ)^k := by
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (s.margin.trans (s.least (s.cp.trans_le hl) hn)) hpow.le)
    rw [one_div,← div_eq_inv_mul,le_div_iff₀ s.Xp,mul_comm]
    exact hlow
  linarith only [s.w_big,hw,he]

end Frame

end
end Sorting.Pooling
