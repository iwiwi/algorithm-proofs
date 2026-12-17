module

public import Sorting.Grid

@[expose] public section

/-!
# A scale for a whole batch

There are X³ grid divisions of width w. Pending items have length above
X²w. Outputs have length at least Xw. Rounding costs at most 4/X per item,
while the stipulated gain is at least 8/X.
-/

namespace Sorting
noncomputable section

structure Scale (c : Params) where
  a : ℕ
  t : ℕ
  X : ℕ
  m : ℕ
  w : ℝ
  a_pos : 0 < a
  a_big : 2*c.p ≤ a
  t_big : 2 ≤ t
  X_eq : X = t^a
  X_big : 8 * t^3 ≤ X
  rate : 1/(t:ℝ) ≤ c.rate
  gain : 1/(t:ℝ) ≤ c.gain
  w_big : (m:ℝ)+1 ≤ w
  w_min : c.minLength ≤ w

namespace Scale
variable {c : Params} (s : Scale c)

def grid : ℕ := s.X ^ 3
def cut : ℝ := (s.X:ℝ)^2 * s.w
def N : ℝ := (s.grid:ℝ) * s.w
def θ : ℝ := (s.a:ℝ)⁻¹
def B (L : ℝ) : ℝ := (s.cut/L) ^ s.θ
def b (L : ℝ) : ℝ := c.rate * s.B L
def unit : ℝ := 4/(s.X:ℝ)

theorem wt : 1 ≤ s.w := by linarith [s.w_big, Nat.cast_nonneg (α := ℝ) s.m]
theorem wp : 0 < s.w := by linarith [s.wt]
theorem tp : 0 < (s.t:ℝ) := Nat.cast_pos.mpr (by have := s.t_big; omega)
theorem t1 : 1 ≤ (s.t:ℝ) := by exact_mod_cast (show 1 ≤ s.t by have := s.t_big; omega)
theorem X1 : 1 < (s.X:ℝ) := by
  have h := s.t_big
  have h' : 8 * 2^3 ≤ s.X := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 3)).trans s.X_big
  exact_mod_cast (show 1 < s.X by omega)
theorem Xp : 0 < (s.X:ℝ) := lt_trans zero_lt_one s.X1
theorem θp : 0 < s.θ := inv_pos.mpr (Nat.cast_pos.mpr s.a_pos)
theorem up : 0 < s.unit := div_pos (by norm_num) s.Xp
theorem u1 : s.unit ≤ 1 := by
  have h : 8 * (s.t:ℝ)^3 ≤ s.X := by exact_mod_cast s.X_big
  rw [unit,div_le_iff₀ s.Xp]
  linarith [one_le_pow₀ s.t1 (n := 3)]
theorem wc : s.w ≤ s.cut :=
  le_mul_of_one_le_left s.wp.le (one_le_pow₀ s.X1.le)
theorem cp : 0 < s.cut := s.wp.trans_le s.wc
theorem N_eq : s.N = (s.X:ℝ)*s.cut := by
  simp only [N,grid,Nat.cast_pow,cut]
  ring
theorem cn : s.cut < s.N := by
  rw [s.N_eq]
  exact lt_mul_of_one_lt_left s.cp s.X1
theorem np : 0 < s.N := s.cp.trans s.cn
theorem xw : s.w ≤ (s.X:ℝ)*s.w := le_mul_of_one_le_left s.wp.le s.X1.le
theorem xwc : (s.X:ℝ)*s.w ≤ s.cut :=
  mul_le_mul_of_nonneg_right (le_self_pow₀ s.X1.le (by decide : (2:ℕ) ≠ 0)) s.wp.le

variable {s} {L D : ℝ}

theorem Bp (s : Scale c) (hl : 0 < L) : 0 < s.B L := Real.rpow_pos_of_pos (div_pos s.cp hl) _
theorem bp (s : Scale c) (hl : 0 < L) : 0 < s.b L := mul_pos c.rate_pos (s.Bp hl)
theorem B_anti (s : Scale c) (hl : 0 < L) (h : L ≤ D) : s.B D ≤ s.B L :=
  Real.rpow_le_rpow (div_nonneg s.cp.le (hl.le.trans h))
    (div_le_div_of_nonneg_left s.cp.le hl h) s.θp.le
theorem B_cut (s : Scale c) : s.B s.cut = 1 := by
  rw [B,div_self s.cp.ne', Real.one_rpow]
theorem B_le (h : s.cut ≤ L) : s.B L ≤ 1 := (s.B_anti s.cp h).trans_eq s.B_cut
theorem B_ge (hL : 0 < L) (h : L ≤ s.cut) : 1 ≤ s.B L :=
  s.B_cut.symm.le.trans (s.B_anti hL h)
theorem B_start (s : Scale c) : s.B s.N = 1/(s.t:ℝ) := by
  have hx := s.Xp
  have hc := s.cp
  rw [B,s.N_eq,show s.cut / ((s.X:ℝ)*s.cut) = 1/(s.X:ℝ) by field_simp,
    Real.div_rpow (by norm_num) hx.le,Real.one_rpow,s.X_eq,Nat.cast_pow,θ,
    Real.pow_rpow_inv_natCast s.tp.le s.a_pos.ne']
theorem B_min (hL : 0 < L) (h : L ≤ s.N) : 1/(s.t:ℝ) ≤ s.B L :=
  s.B_start.symm.le.trans (s.B_anti hL h)
theorem B_mul (s : Scale c) (hL : 0 < L) (hD : 0 < D) :
    s.B L * (L/D)^s.θ = s.B D := by
  unfold B
  rw [← Real.mul_rpow (div_nonneg s.cp.le hL.le) (div_nonneg hL.le hD.le)]
  congr 1
  field_simp

theorem b_min (hL : 0 < L) (h : L ≤ s.N) : 1 / (s.t:ℝ)^2 ≤ s.b L := by
  rw [sq, ← one_mul (1:ℝ), ← div_mul_div_comm]
  exact mul_le_mul s.rate (B_min hL h) (one_div_nonneg.mpr s.tp.le) c.rate_pos.le

theorem b_min_X (hL : 0 < L) (h : L ≤ s.N) : 1 / (s.X:ℝ) ≤ s.b L := by
  apply le_trans _ (b_min hL h)
  have ht : (s.t:ℝ)^2 ≤ (s.t:ℝ)^3 := pow_le_pow_right₀ s.t1 (by decide)
  have hb : 8 * (s.t:ℝ)^3 ≤ s.X := by exact_mod_cast s.X_big
  exact one_div_le_one_div_of_le (by have := s.tp; positivity) (by linarith [s.Xp])

theorem enough (hL : 0 < L) (h : L ≤ s.N) : 1/(s.b L)^c.p ≤ (s.X:ℝ) := by
  have hp := s.tp
  calc
    _ ≤ 1/(1/(s.t:ℝ)^2)^c.p :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) (b_min hL h) _)
    _ = (s.t:ℝ)^(2*c.p) := by simp [one_div,inv_pow,pow_mul]
    _ ≤ (s.X:ℝ) := by
      rw [s.X_eq,Nat.cast_pow]
      exact pow_le_pow_right₀ s.t1 s.a_big

theorem progress (hL : 0 < L) (h : L ≤ s.N) : 2*s.unit ≤ c.gain * s.b L := by
  have ht := s.tp
  have hx := s.Xp
  apply le_trans _ (mul_le_mul s.gain (b_min hL h) (by positivity) c.gain_pos.le)
  have hb : 8 * (s.t:ℝ)^3 ≤ s.X := by exact_mod_cast s.X_big
  unfold unit
  field_simp
  linarith

end Scale
end
end Sorting
