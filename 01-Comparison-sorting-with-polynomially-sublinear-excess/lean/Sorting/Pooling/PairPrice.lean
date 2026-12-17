module

public import Sorting.Pooling.Pair

@[expose] public section

/-!
# Paying for the running fees when a pair separates
-/

namespace Sorting.Pooling
open Finset

noncomputable section

namespace Pair
open Box

variable {x B b θ L T : ℝ} {k d n : ℕ} {A U : Box}

def tilt (B : ℝ) := Real.log 2*B/4
def margin (B : ℝ) := B/10000
def fee (B : ℝ) := 37*B/100000

theorem margin_p (hb : 0 < B) : 0 < margin B := div_pos hb (by norm_num)
theorem fee_p (hb : 0 < B) : 0 < fee B := by unfold fee;positivity
theorem tilt_p (hb : 0 < B) : 0 < tilt B := by have := ln_positive;unfold tilt;positivity

structure Control (L B θ T : ℝ) (k : ℕ) : Prop where
  lp : 0 < L
  bp : 0 < B
  bs : B ≤ 1/1000
  tp : 0 ≤ θ
  ts : θ ≤ 1/20000
  size : L ≤ (2:ℝ)^45*T
  dyad : T = (1-margin B)*2^k

theorem rise {r e : ℝ} (hr : 0 ≤ r) (he : 0 ≤ e) (hu : r ≤ 1+e)
    (hp : 1+e ≤ pace) (d : ℕ) :
    r^d ≤ 1+e*work d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ',work_next]
    have hm := mul_le_mul hu ih (pow_nonneg hr _) (by positivity)
    linarith only [hm,mul_le_mul_of_nonneg_right hp (mul_nonneg he (work_nn d))]

theorem powers (hx : 0 < x) (ht : 0 ≤ θ) (ht' : θ ≤ 1/20000)
    (h : x ≤ (2:ℝ)^46*25^d) :
    x^θ ≤ 1+17/10000+181/1000000*work d := by
  have hs : ((2:ℝ)^46)^θ ≤ 1+17/10000 :=
    power_two_bound (by positivity) le_rfl ht (by norm_num)
      (by norm_num;linarith only [ht'])
  have hq : (25:ℝ)^θ ≤ 1+18/100000 :=
    power_two_bound (by norm_num) (by norm_num : (25:ℝ) ≤ 2^5) ht (by norm_num)
      (by norm_num;linarith only [ht'])
  have hu := rise (by positivity) (by norm_num) hq (by norm_num [pace]) d
  apply le_trans (Real.rpow_le_rpow hx.le h ht)
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 25),
    mul_comm (d:ℝ), Real.rpow_mul_natCast (by norm_num)]
  have h₁ := mul_le_mul hs hu (by positivity) (by norm_num)
  linarith only [h₁, work_nn d]

theorem floor_length (hl : 0 < L) (hb : 0 < b) (hb' : b ≤ 1/2)
    (hd : d ≤ fuel b) (hx : 0 < x) (hw : L/x ≤ (2:ℝ)^46*25^d) :
    L*b^200 ≤ x := by
  have hn := lg_small hb hb'
  have hf := fuel_bound hb
  rw [lg_inv,max_eq_right (by linarith only [hn])] at hf
  have hs := (Nat.cast_le.mpr hd).trans hf
  have he := lg_mono (div_pos hl hx) hw
  rw [lg_mul (by positivity) (by positivity),lg_pow (x := 25) d,lg_two_pow] at he
  have hh := lg_mono (by norm_num : (0:ℝ) < 25) (by norm_num : (25:ℝ) ≤ 2^5)
  rw [lg_two_pow] at hh
  apply length_floor hb hl hx
  norm_num at hh he ⊢
  linarith only [hs,hn,he,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) d)]

namespace Control
variable (c : Control L B θ T k)
include c

theorem thickness : margin B ≤ 1/2 := by unfold margin;linarith only [c.bs]

theorem widths (hw : T/2 ≤ U.wx ∧ T/2 ≤ U.wy)
    (h : Isolated U A (margin B) (fee B) (fuel (margin B)) d n) :
    L/A.wx ≤ (2:ℝ)^46*25^d ∧ L/A.wy ≤ (2:ℝ)^46*25^d := by
  rw [div_le_iff₀ A.wxp,div_le_iff₀ A.wyp]
  constructor <;> linarith only [c.size,hw.1,hw.2,h.keep.left,h.keep.right]

theorem fail_charge (hw : T/2 ≤ U.wx ∧ T/2 ≤ U.wy)
    (h : Isolated U A (margin B) (fee B) (fuel (margin B)) d n) :
    (n:ℝ) + lg A.wx + B*(L/A.wx)^θ + lg A.wy + B*(L/A.wy)^θ ≤
      lg U.area + 2*B + 8/1000*B := by
  obtain ⟨hl,hr⟩ := c.widths hw h
  have h₁ := mul_le_mul_of_nonneg_left (powers (div_pos c.lp A.wxp) c.tp c.ts hl) c.bp.le
  have h₂ := mul_le_mul_of_nonneg_left (powers (div_pos c.lp A.wyp) c.tp c.ts hr) c.bp.le
  have hc := h.cost
  rw [lg_mul A.wxp A.wyp,fee,margin] at hc
  linarith only [h₁,h₂,hc,c.bp,mul_nonneg c.bp.le (work_nn d)]

end Control
end Pair

end
end Sorting.Pooling
