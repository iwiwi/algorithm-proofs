module

public import Sorting.Pooling.CRootGame
public import Sorting.Pooling.CNominal

@[expose] public section

/-!
# Sufficiently interior ranks give exact splits
-/

namespace Sorting.Crown
open Tourney hiding bits bins inflation bins_pos bins_rpos bins_one bins_cast bits_le inf_pos inf_large Retention
open Finset

noncomputable section

variable {A B D : Band} {r j i k n : ℕ} {Y E E' : ℝ} {F G : ℕ → ℝ}

theorem tail_mass (hr : Reward n F E) (hi : i ≤ n) :
    ((n:ℝ)-i)/(2*n) ≤ 1 - Reward.edge n F i := by
  have hh (a b : ℕ) (ha : a ≤ b) (hb : b ≤ n) :
      ((b:ℝ)-a)/(2*n) ≤ Reward.edge n F b - Reward.edge n F a := by
    induction b,ha using Nat.le_induction with
    | base => simp
    | succ b hab ih =>
      have hm := (hr.mass_bounds hb).1
      rw [Reward.mass] at hm
      rw [Nat.cast_succ,show (b:ℝ)+1-a = (b-a)+1 by ring,add_div]
      linarith only [ih (Nat.le_of_lt hb),hm]
  simpa only [Reward.edge_last hr.count] using hh i n hi le_rfl

theorem Good.tail (hi : Good j k) (hj : 0 < j) (hr : Reward (bins j) F E) :
    edgeLoss j/2 ≤ 1 - Reward.edge (bins j) F (k+1) := by
  apply le_trans _ (tail_mass hr hi.lt)
  rw [← lost hj,div_div,mul_comm (bins j:ℝ)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact le_sub_iff_add_le'.mpr (by exact_mod_cast hi.2)

theorem RootBin.skinny (h : RootBin A Y r F i) (hy : 0 ≤ Y) (hi : Good r i)
    (hr : Reward (bins r) F E) :
    1 - 4/(margin r:ℝ) ≤ (A.lo / A.hi)^size r := by
  have hu : (margin r:ℝ)/(2*bins r) ≤ Reward.edge (bins r) F (i+1) := by
    have h₁ := (abs_sub_le_iff.mp (hr.deviation hi.lt)).2
    have h₂ := mul_le_mul_of_nonneg_right hr.small (step_nn (bins r) (i+1))
    unfold step at h₂
    rw [mul_comm (2:ℝ),← div_div]
    have he := div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr
      (hi.1.trans (Nat.le_succ i))) (bins_rpos r).le
    linarith only [he,h₁,h₂]
  have hv := (hr.mass_bounds hi.lt).2
  rw [Reward.mass] at hv
  have he : Reward.edge (bins r) F (i+1) - Reward.edge (bins r) F i ≤
      4/(margin r:ℝ)*Reward.edge (bins r) F (i+1) := by
    apply hv.trans
    apply le_trans _ (mul_le_mul_of_nonneg_left hu (div_nonneg (by norm_num) (margin_rpos r).le))
    have hm := margin_rpos r
    have hb := bins_rpos r
    apply le_of_eq;field_simp;ring
  rw [div_pow,le_div_iff₀ (pow_pos A.hp _),h.1,h.2,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hy _)
  linarith only [he]

theorem center_le (A : Band) (j : ℕ) : centerPow A j ≤ A.hi^size j := by
  change (A.lo^size j+A.hi^size j)/2 ≤ _
  linarith only [pow_le_pow_left₀ A.nnlo A.proper.le (size j)]

theorem RootBin.regular (h : RootBin A Y r F i) (hy : 0 ≤ Y) (hi : Good r i)
    (hr : Reward (bins r) F E) (hj : j ≤ r) (hk : k < bins j)
    (hg : Reward (bins j) G E')
    (hc : edgeLoss r/2 ≤ 1 - Reward.edge (bins j) G (k+1)) :
    Regular A j G k := by
  have h₁ : 4/(margin r:ℝ) ≤ edgeLoss r/2 := by
    have hm : 1/(margin r:ℝ) ≤ edgeLoss r/16 := by
      rw [edgeLoss,div_div]
      exact one_div_le_one_div_of_le (mul_pos (mul_pos huge_pos (Nat.cast_pos.mpr (size_pos r))) (by norm_num))
        (by linarith only [margin_big r])
    rw [div_eq_mul_one_div (4:ℝ)]
    linarith only [hm,loss_pos r]
  have hh := h.skinny hy hi hr
  have he := pow_le_pow_of_le_one (div_nonneg A.nnlo A.hp.le)
    ((div_le_one A.hp).mpr A.proper.le) (size_mono hj)
  apply le_trans (mul_le_mul_of_nonneg_left (center_le A j) (hg.edge_bounds hk).1)
  rw [← le_div_iff₀ (pow_pos A.hp _),← div_pow]
  linarith only [he,h₁,hc,hh]

theorem RootBin.reg_good (h : RootBin A Y r F i) (hy : 0 ≤ Y) (hi : Good r i)
    (hr : Reward (bins r) F E) (hj : j ≤ r) (hp : 0 < j) (hk : Good j k)
    (hg : Reward (bins j) G E') : Regular A j G k :=
  h.regular hy hi hr hj hk.lt hg
    ((div_le_div_of_nonneg_right (loss_mono hj) (by norm_num : (0:ℝ) ≤ 2)).trans (hk.tail hp hg))

theorem RootBin.reg_zero (h : RootBin A Y r F i) (hy : 0 ≤ Y) (hi : Good r i)
    (hr : Reward (bins r) F E) (hp : 0 < r) (hg : Reward (bins 0) G E') :
    Regular A 0 G 0 := by
  have hb : bins 0 = 2 := rfl
  apply h.regular hy hi hr (Nat.zero_le _) (show 0 < bins 0 from bins_pos _) hg
  have hh := tail_mass hg (show 1 ≤ bins 0 from bins_pos _)
  rw [hb,Nat.cast_ofNat,Nat.cast_one] at hh
  rw [hb]
  have hl := loss_mono hp
  rw [loss_succ] at hl
  linarith only [hh,hl,loss_small 0]

end
end Sorting.Crown
