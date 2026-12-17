module

public import Sorting.Moment

@[expose] public section

/-!
# Allowance for one partially exposed maximum

Level j contains 2^j items with upper bound u. The maximum has projection
width w. U and V are the respective inverse powers of u and w after scaling.
Using V−U as the extra term permits the same exponent at every level.
-/

namespace Sorting.Tourney
noncomputable section

def H : ℝ := 120000
def K : ℝ := 300
def ξ : ℝ := 1/100
def e (j : ℕ) : ℝ := (5/4)^j
def t (j : ℕ) : ℝ := (4/3)^j
def r (j : ℕ) : ℝ := (7/4)^j
def mass (θ : ℝ) (j : ℕ) := (2:ℝ)^j + θ*H*((2:ℝ)^j-r j)
def W (θ : ℝ) (j : ℕ) (U V : ℝ) := mass θ j * U + e j * (V-U)

theorem Hpos : 0 < H := by unfold H; positivity
theorem Kpos : 0 < K := by unfold K; positivity
theorem ξpos : 0 < ξ := by unfold ξ; positivity

theorem e_one (j : ℕ) : 1 ≤ e j := one_le_pow₀ (by norm_num)
theorem t_one (j : ℕ) : 1 ≤ t j := one_le_pow₀ (by norm_num)
theorem r_one (j : ℕ) : 1 ≤ r j := one_le_pow₀ (by norm_num)
theorem e_pos (j : ℕ) : 0 < e j := zero_lt_one.trans_le (e_one j)
theorem t_pos (j : ℕ) : 0 < t j := zero_lt_one.trans_le (t_one j)
theorem r_pos (j : ℕ) : 0 < r j := zero_lt_one.trans_le (r_one j)

theorem et_le (j : ℕ) : e j*t j ≤ r j := by
  rw [e,t,← mul_pow,r]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
theorem t_le (j : ℕ) : t j ≤ r j := pow_le_pow_left₀ (by norm_num) (by norm_num) _
theorem r_le (j : ℕ) : r j ≤ (2:ℝ)^j := pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem mass_le {θ : ℝ} (hs : θ*H ≤ 1) (j : ℕ) :
    mass θ j ≤ 2*(2:ℝ)^j := by
  unfold mass
  linarith only [mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr (r_le j)),r_pos j]

@[simp] theorem W_zero (θ U V : ℝ) : W θ 0 U V = V := by
  simp [W,mass,r,e]

theorem mass_succ (θ : ℝ) (j : ℕ) :
    mass θ (j+1) = 2*mass θ j + θ*H*r j/4 := by
  unfold mass r
  rw [pow_succ,pow_succ]
  ring
theorem e_succ (j : ℕ) : e (j+1) = e j + e j/4 := by unfold e;rw [pow_succ];ring

/-- Charges for the growth of the two cap terms and the carried width. -/
def levy (θ : ℝ) (j : ℕ) (U V : ℝ) :=
  8*K*θ*r j*U + ξ*e j*(V-U)

def tailPrice (b β θ : ℝ) (j : ℕ) (U V : ℝ) :=
  b^2 + β*levy θ j U V

structure Growth (θ : ℝ) (j d : ℕ) (U V X Y S T : ℝ) : Prop where
  u1 : U ≤ X
  u2 : U ≤ Y
  cap1 : (2:ℝ)^j*(X-U) ≤ K*θ*t j*Box.ratio^d*U
  cap2 : (2:ℝ)^j*(Y-U) ≤ K*θ*t j*Box.ratio^d*U
  width1 : S-U ≤ K*θ*t j*Box.ratio^d*U + (1+ξ*Box.ratio^d)*(V-U)
  width2 : T-U ≤ K*θ*t j*Box.ratio^d*U

variable {b θ β U V X Y S T : ℝ} {j d : ℕ}

theorem tailPrice_pos (hb : 0 < b) (hβ : 0 ≤ β) (ht : 0 ≤ θ) (hu : 0 ≤ U) (hv : U ≤ V) :
    0 < tailPrice b β θ j U V := by
  have he := e_pos j
  have hr := r_pos j
  have hk := Kpos
  have hξ := ξpos
  have hw := sub_nonneg.mpr hv
  unfold tailPrice levy
  positivity

theorem Growth.sum (h : Growth θ j d U V X Y S T) (hs : θ*H ≤ 1)
    (ht : 0 ≤ θ) (hu : 0 ≤ U) :
    W θ j X S + W θ j Y T ≤ W θ (j+1) U V - θ*H*r j*U/4 - e j*(V-U)/4 +
      levy θ j U V*Box.ratio^d := by
  have hx := mul_le_mul_of_nonneg_right (mass_le hs j) (sub_nonneg.mpr h.u1)
  have hy := mul_le_mul_of_nonneg_right (mass_le hs j) (sub_nonneg.mpr h.u2)
  have ht₁ := mul_le_mul_of_nonneg_left (sub_le_sub le_rfl h.u1 : S-X ≤ S-U) (e_pos j).le
  have ht₂ := mul_le_mul_of_nonneg_left (sub_le_sub le_rfl h.u2 : T-Y ≤ T-U) (e_pos j).le
  have hw₁ := mul_le_mul_of_nonneg_left h.width1 (e_pos j).le
  have hw₂ := mul_le_mul_of_nonneg_left h.width2 (e_pos j).le
  have hp : 0 ≤ K*θ*Box.ratio^d*U :=
    mul_nonneg (mul_nonneg (mul_nonneg Kpos.le ht) (pow_nonneg Box.ratio_pos.le d)) hu
  have ha := mul_le_mul_of_nonneg_right (t_le j) hp
  have hb := mul_le_mul_of_nonneg_right (et_le j) hp
  have hp' := mul_nonneg (r_pos j).le hp
  simp only [W,levy,mass_succ,e_succ]
  linarith only [hx,hy,ht₁,ht₂,hw₁,hw₂,h.cap1,h.cap2,ha,hb,hp']

theorem levy_absorb (ht : 0 ≤ θ) (hu : 0 ≤ U) (hv : U ≤ V) :
    12 * levy θ j U V ≤ θ*H*r j*U/4 + e j*(V-U)/4 := by
  have h₁ := mul_nonneg (mul_nonneg ht (r_pos j).le) hu
  have h₂ := mul_nonneg (e_pos j).le (sub_nonneg.mpr hv)
  unfold levy K ξ H
  linarith only [h₁,h₂]

/-- The separation cost with the reserve changes, in bits. -/
theorem Growth.account (h : Growth θ j d U V X Y S T) (hs : θ*H ≤ 1)
    (ht : 0 ≤ θ) (hu : 0 ≤ U) (hv : U ≤ V) (hβ : 0 ≤ β)
    {z : ℝ} (hc : z + tailPrice b β θ j U V * Box.ratio^d ≤
      12 * tailPrice b β θ j U V) :
    z + β * (W θ j X S + W θ j Y T - W θ (j+1) U V) ≤ 12*b^2 := by
  have hh := mul_le_mul_of_nonneg_left (h.sum hs ht hu) hβ
  have ha := mul_le_mul_of_nonneg_left (levy_absorb (j := j) ht hu hv) hβ
  have hpos := mul_nonneg (sq_nonneg b) (pow_nonneg Box.ratio_pos.le d)
  unfold tailPrice at hc
  linarith only [hh,ha,hpos,hc]

end
end Sorting.Tourney
