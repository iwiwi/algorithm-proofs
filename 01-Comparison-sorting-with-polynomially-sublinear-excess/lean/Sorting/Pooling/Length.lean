module

public import Sorting.Pooling.Shape

@[expose] public section

/-!
# Length profiles for the two members of a future pair
-/

namespace Sorting.Pooling.Fold
open Finset

noncomputable section


def lower (s : Bool) : ℝ := if s then 156/100 else 26/10
def upper (s : Bool) : ℝ := if s then 198/100 else 70
def coeff (j : ℕ) : ℝ := 69/100-(j:ℝ)/1000

def weight (s : Bool) (Z l : ℝ) := if s then 1/l else Z/((l+Z)*(l+2*Z))
def frac (s : Bool) (Z l : ℝ) := coeff 0 * (l*weight s Z l)
def factor (Z l : ℝ) := Z/(l+Z)

structure Scale (Z : ℝ) : Prop where
  lo : 1/2^34 ≤ Z
  hi : Z ≤ 1/2^33

def Length (Z : ℝ) (j : ℕ) (s : Bool) (l : ℝ) : Prop :=
  (lower s + (j:ℝ)/10^4)*Z ≤ l ∧ l ≤ (upper s - (j:ℝ)/10^4)*Z
instance (Z : ℝ) (j : ℕ) (s : Bool) (l : ℝ) : Decidable (Length Z j s l) := by
  unfold Length;infer_instance

variable {l r Z : ℝ} {s : Bool} {j : ℕ}

theorem coeff_zero : coeff 0 = 69/100 := by norm_num [coeff]
theorem coeff_range (hj : j ≤ 6) : 68/100 ≤ coeff j ∧ coeff j ≤ 69/100 := by
  have he : (j:ℝ) ≤ 6 := by exact_mod_cast hj
  unfold coeff
  constructor <;> linarith only [he,Nat.cast_nonneg (α := ℝ) j]

theorem Scale.pos (hz : Scale Z) : 0 < Z := lt_of_lt_of_le (by norm_num) hz.lo

theorem Length.bounds (h : Length Z j s l) (hz : Scale Z) : lower s * Z ≤ l ∧ l ≤ upper s * Z := by
  have hp := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hz.pos.le
  constructor <;> linarith only [h.1,h.2,hp]

theorem Length.range (h : Length Z j s l) (hz : Scale Z) : 1/10^11 ≤ l ∧ l ≤ 1/10^8 := by
  have hh := h.bounds hz
  cases s <;> simp only [lower,upper,Bool.false_eq_true,ite_true,ite_false] at hh <;>
    constructor <;> linarith only [hh.1,hh.2,hz.lo,hz.hi]

theorem Length.pos (h : Length Z j s l) (hz : Scale Z) : 0 < l :=
  lt_of_lt_of_le (by norm_num) (h.range hz).1

theorem weight_pos (hp : 0 < Z) (hl : 0 < l) (s : Bool) : 0 < weight s Z l := by
  unfold weight
  split <;> positivity

theorem weight_upper (hp : 0 < Z) (hl : 0 < l) (s : Bool) : weight s Z l ≤ 1/l := by
  unfold weight
  split
  · exact le_rfl
  rw [div_le_div_iff₀ (by positivity) hl]
  linarith only [mul_pos hp hl,sq_nonneg l,sq_nonneg Z]

theorem Length.fee (h : Length Z j s l) (hz : Scale Z) :
    In01 (frac s Z l) := by
  have hp := h.pos hz
  have hw := weight_pos hz.pos hp s
  rw [frac,coeff_zero]
  have hu := mul_le_mul_of_nonneg_left (weight_upper hz.pos hp s) hp.le
  rw [mul_one_div,div_self hp.ne'] at hu
  exact ⟨by positivity,by linarith only [hu]⟩

theorem fraction_short (Z : ℝ) (hp : 0 < l) : frac true Z l = 69/100 := by
  rw [frac,weight,ite_eq_left rfl,mul_one_div,div_self hp.ne',mul_one,coeff_zero]

theorem fraction_long (hz : Scale Z) (hp : 0 < l) :
    frac false Z l = 69/100*(factor Z (l/2)-factor Z l) := by
  have := hz.pos
  simp only [frac,weight,coeff_zero,Bool.false_eq_true,ite_false,factor]
  field_simp
  ring

theorem factor_nn (hz : Scale Z) (hp : 0 < l) : 0 ≤ factor Z l := by
  have := hz.pos
  unfold factor;positivity

theorem factor_anti (hz : Scale Z) (hp : 0 < l) (he : l ≤ r) : factor Z r ≤ factor Z l :=
  div_le_div_of_nonneg_left hz.pos.le (add_pos hp hz.pos) (add_le_add he le_rfl)

theorem Length.last (h : Length Z j false l) (hz : Scale Z) :
    factor Z (l/2) ≤ 44/100 := by
  have hw := (h.bounds hz).1
  norm_num [lower] at hw
  have := hz.pos
  have := h.pos hz
  rw [factor,div_le_iff₀ (by positivity)]
  linarith


theorem close_weight (hz : Scale Z) (hr : 1/10^11 ≤ r) (hl : 0 < l)
    (hd : |r-l| ≤ 1/10^18) (s : Bool) :
    weight s Z l ≤ (1001/1000)*weight s Z r := by
  have he : r ≤ 10001/10000*l := by linarith only [(abs_le.mp hd).2,hr]
  have hp : 0 < r := by linarith only [hr]
  have hZ := hz.pos
  unfold weight
  split
  · rw [←mul_div_assoc,div_le_div_iff₀ hl hp]
    linarith only [he,hl]
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have ha := mul_le_mul (show r+Z ≤ 10001/10000*(l+Z) by linarith only [he,hZ])
    (show r+2*Z ≤ 10001/10000*(l+2*Z) by linarith only [he,hZ]) (by positivity) (by positivity)
  have hb := mul_le_mul_of_nonneg_left ha hZ.le
  linarith only [hb,show 0 < Z*(l+Z)*(l+2*Z) by positivity]

theorem Length.previous (h : Length Z (j+1) s l) (hz : Scale Z) (hj : j+1 ≤ 6)
    (hd : |r-l| ≤ 1/10^18) :
    Length Z j s r ∧ coeff (j+1)*weight s Z l ≤ coeff j*weight s Z r := by
  have he : Length Z j s r := by
    unfold Length at h ⊢
    rw [Nat.cast_succ] at h
    constructor <;> linarith only [h.1,h.2,(abs_le.mp hd).1,(abs_le.mp hd).2,hz.lo]
  have hu := close_weight hz (he.range hz).1 (h.pos hz) hd s
  have hw : coeff (j+1)* (1001/1000) ≤ coeff j := by
    unfold coeff
    rw [Nat.cast_succ]
    linarith only [Nat.cast_nonneg (α := ℝ) j]
  refine ⟨he,(mul_le_mul_of_nonneg_left hu (by linarith only [(coeff_range hj).1])).trans ?_⟩
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right hw (weight_pos hz.pos (he.pos hz) s).le


end
end Sorting.Pooling.Fold
