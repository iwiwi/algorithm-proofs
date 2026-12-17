module

public import Sorting.Pooling.CLog

@[expose] public section

/-!
# Changing units and restoring a floor on output lengths
-/

namespace Sorting.Crown
open Tourney
open Finset

noncomputable section

open Pooling (theta Ready)

def slope (B : ℝ) := 3/4*theta*B
def unitCost (B : ℝ) := 1-slope B
def cutCost (B : ℝ) := slope B/unitCost B
def beta (B : ℝ) := (B/20000000)/unitCost B
def baseTax (B : ℝ) := theta*B/1000
def floorWidth (B : ℝ) := (Pooling.Pair.margin B)^200
def fee (B x : ℝ) := lg x + B*(1/x)^theta
def fund (B : ℝ) := 44*theta*B

structure Config (B L : ℝ) : Prop where
  bp : 0 < B
  tiny : B ≤ 1/10^40
  lo : 1/200 ≤ L
  hi : L ≤ 1

namespace Config
variable {B L : ℝ} (h : Config B L)
include h

theorem lp : 0 < L := by linarith only [h.lo]
theorem sp : 0 < slope B := mul_pos (mul_pos (by norm_num) theta_p) h.bp
theorem up : 9/10 ≤ unitCost B := by
  unfold unitCost slope theta
  linarith only [h.tiny]
theorem pos : 0 < unitCost B := by linarith only [h.up]
theorem one : unitCost B ≤ 1 := sub_le_self _ h.sp.le
theorem bp' : 0 < beta B := div_pos (div_pos h.bp (by norm_num)) h.pos
theorem small : Small L (cutCost B) (baseTax B) (beta B) :=
  ⟨h.lp,(div_pos h.sp h.pos).le,div_pos (mul_pos theta_p h.bp) (by norm_num),h.bp'.le⟩

theorem cut_eq : unitCost B * (1+cutCost B) = 1 := by
  rw [cutCost,mul_add,mul_one,mul_div_cancel₀ _ h.pos.ne',unitCost,sub_add_cancel]

theorem amount : unitCost B*beta B = B/20000000 :=
  mul_div_cancel₀ _ h.pos.ne'

theorem budget_le :
    unitCost B*(300*beta B + 12*baseTax B + 115/2*cutCost B) ≤ fund B := by
  have he := h.cut_eq
  have hu := mul_le_mul_of_nonneg_right h.one h.small.bp.le
  unfold fund
  have ha := h.amount
  simp only [unitCost,slope,baseTax,theta] at he hu ha ⊢
  linarith only [he,hu,ha,h.bp]

theorem floor_p : 0 < floorWidth B := pow_pos (Pooling.Pair.margin_p h.bp) _

theorem floor_le : floorWidth B ≤ L := by
  have hm := Pooling.Pair.margin_p h.bp
  have he : Pooling.Pair.margin B ≤ 1/200 := by unfold Pooling.Pair.margin;linarith only [h.tiny]
  exact le_trans (pow_le_of_le_one hm.le (he.trans (by norm_num)) (by decide : 200 ≠ 0))
    (he.trans h.lo)

theorem floor_big : 10^10/B ≤ (L/floorWidth B)^eta := by
  have hb := h.bp
  have hs := h.floor_p
  have hx : 0 < 10^10/B := by positivity
  have he : (10^10/B)^160 * floorWidth B = (10^40*B)^40*(1/10000)^200 := by
    unfold floorWidth Pooling.Pair.margin
    rw [div_pow,div_pow,show B^200 = B^160*B^40 from pow_add B 160 40,←pow_mul,
      mul_pow,←pow_mul]
    field_simp
  have hu : (10^10/B)^160 ≤ L/floorWidth B := by
    rw [le_div_iff₀ hs,he]
    have h₁ : 10^40 * B ≤ 1 := by linarith only [h.tiny]
    have h₂ : ((1:ℝ)/10000)^200 ≤ 1/10000 :=
      pow_le_of_le_one (by norm_num) (by norm_num) (by decide)
    exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) h₁)).trans
      (h₂.trans (by linarith only [h.lo]))
  have hw := Real.rpow_le_rpow (pow_nonneg hx.le _) hu eta_pos.le
  rwa [←Real.rpow_natCast_mul hx.le,show ((160:ℕ):ℝ)*eta=1 by norm_num [eta],Real.rpow_one] at hw

theorem restore : 2 ≤ eta*beta B*(L/floorWidth B)^eta := by
  have he := mul_le_mul_of_nonneg_right h.one h.bp'.le
  rw [h.amount,one_mul] at he
  have hb := h.bp
  refine le_trans ?_ (mul_le_mul (mul_le_mul_of_nonneg_left he eta_pos.le) h.floor_big
    (by positivity) (mul_nonneg eta_pos.le h.bp'.le))
  rw [←mul_div_assoc,le_div_iff₀ hb,eta]
  linarith only [hb]


theorem fee_le {s : Span} (hs : s.Within L) :
    s.fee B theta - fee B L ≤ unitCost B*(s.price L (beta B) eta - lg L) := by
  have hl := h.lp
  have hp : 1 ≤ L/s.len := (one_le_div s.pos).mpr ((sub_le_self s.hi hs.1).trans hs.2)
  have hu := surcharge h.lo hp h.bp
  rw [lg_div hl s.pos,←slope] at hu
  have he : (1/s.len)^theta = (1/L)^theta * (L/s.len)^theta := by
    rw [←Real.mul_rpow (by positivity) (div_pos hl s.pos).le, div_mul_div_cancel₀ hl.ne']
  rw [Span.fee,Span.price,fee,he,Span.price]
  have ha := congrArg (fun t : ℝ => t*(L/s.len)^eta) h.amount
  simp only [unitCost] at ha ⊢
  linarith only [ha,hu]

theorem pad_le {s : Span} (hs : s.Within L) :
    (s.pad L (floorWidth B)).fee B theta - fee B L ≤
      unitCost B*(s.price L (beta B) eta - lg L) :=
  (h.fee_le (Span.pad_spec hs h.floor_le).1).trans (mul_le_mul_of_nonneg_left
    (sub_le_sub (Span.pad_price hs h.floor_le h.bp'.le h.restore) le_rfl) h.pos.le)

theorem padded {s : Span} {x : ℝ} (hs : s.Within L) (hx : s.Has x) :
    (s.pad L (floorWidth B)).Within L ∧ Ready B (s.pad L (floorWidth B)) ∧
      (s.pad L (floorWidth B)).Has x := by
  obtain ⟨hw,hi,he⟩ := Span.pad_spec hs h.floor_le
  exact ⟨hw,⟨hw.1,hw.2.trans h.hi,by rw [he,one_mul];exact le_max_left _ _⟩,
    hi.1.trans hx.1,hx.2.trans hi.2⟩

theorem tilt_amount {a : ℝ} (hp : 0 < a) : a / unitCost B ≤ 2*a := by
  rw [div_le_iff₀ h.pos]
  linarith only [hp,mul_le_mul_of_nonneg_left h.up hp.le]


end Config

end
end Sorting.Crown
