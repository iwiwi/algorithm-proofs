module

public import Sorting.Pooling.CInterior

@[expose] public section

/-!
# Cumulative displacement of a requested endpoint
-/

namespace Sorting.Crown
open Tourney hiding bits bins inflation bins_pos bins_rpos bins_one bins_cast bits_le inf_pos inf_large Retention
open Finset

noncomputable section

variable {A B D : Band} {r j i k n : ℕ} {Y E b x y z u v t L : ℝ} {F : ℕ → ℝ}

theorem root_stable (hn : 0 < n) (hx : 0 ≤ x) (hy : 0 < y)
    (he : E ≤ 1/2) (hp : 0 ≤ E) (hd : |x^n - y^n| ≤ E*y^n) :
    (n:ℝ) * |x-y| ≤ 2*E*y := by
  have hpos := pow_pos hy n
  obtain ⟨h₁,h₂⟩ := abs_sub_le_iff.mp hd
  rcases le_total x y with ha|ha
  · rw [abs_of_nonpos (sub_nonpos.mpr ha),neg_sub]
    have hh := (pow_gap hx ha n).1
    have hl : y^n ≤ 2*x^n := by
      linarith only [h₂,mul_le_mul_of_nonneg_right he hpos.le]
    apply (mul_le_mul_iff_of_pos_right hpos).mp
    have hv := mul_le_mul_of_nonneg_left hl
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr ha))
    linarith only [hh,hv,mul_le_mul_of_nonneg_left h₂ hy.le]
  · rw [abs_of_nonneg (sub_nonneg.mpr ha)]
    have hh := (pow_gap hy.le ha n).1
    have hv : (n:ℝ)*(x-y) ≤ x*E := by
      apply (mul_le_mul_iff_of_pos_right hpos).mp
      linarith only [hh,mul_le_mul_of_nonneg_left h₁ hx]
    have hb : x ≤ 2*y := by
      have hc : (1:ℝ) ≤ n := by exact_mod_cast hn
      linarith only [hv,mul_le_mul_of_nonneg_left he hx,
        mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr ha)]
    linarith only [hv,mul_le_mul_of_nonneg_right hb hp]

theorem edge_stable (hr : Reward (bins r) F E) (hi : i ≤ bins r) (hi' : 0 < i)
    (hy : 0 < Y) (hx : 0 ≤ x) (he : x^size r = Reward.edge (bins r) F i * Y^size r)
    (hb : E ≤ 2*b*size r) :
    |x - Y*rootAt r (bins r) i| ≤ 4*b*(Y*rootAt r (bins r) i) := by
  have hp : 0 < Y*rootAt r (bins r) i :=
    mul_pos hy (rad_p _ (div_pos (Nat.cast_pos.mpr hi') (bins_rpos _)))
  have hd : |x^size r - (Y*rootAt r (bins r) i)^size r| ≤
      E*(Y*rootAt r (bins r) i)^size r := by
    rw [he,mul_pow,rootAt_pow,step,mul_comm (Y^size r),← sub_mul,abs_mul,
      abs_of_pos (pow_pos hy _),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hr.deviation hi) (pow_pos hy _).le
  apply (mul_le_mul_iff_of_pos_left (Nat.cast_pos.mpr (size_pos r) : 0 < (size r:ℝ))).mp
  have he' := root_stable (size_pos r) hx hp hr.small hr.E_nn hd
  linarith only [he',mul_le_mul_of_nonneg_right hb hp.le]

def pivot (A : Band) (j : ℕ) := rad j (centerPow A j)
theorem pivot_pos (A : Band) (j : ℕ) : 0 < pivot A j := rad_p j (A.power j).center_pos
theorem pivot_power (A : Band) (j : ℕ) : pivot A j ^ size j = centerPow A j :=
  pow_rad j (A.power j).center_pos.le
theorem pivot_le (A : Band) (j : ℕ) : pivot A j ≤ A.hi :=
  (rad_mono j (A.power j).center_pos.le (center_le A j)).trans_eq (rad_pow j A.hp.le)

theorem RootBin.upper (h : RootBin A Y r F i) (hy : 0 < Y) (hi : Good r i)
    (hr : Reward (bins r) F E) : A.hi ≤ Y := by
  apply (pow_le_pow_iff_left₀ A.hp.le hy.le (size_pos r).ne').mp
  rw [h.2]
  exact mul_le_of_le_one_left (pow_pos hy _).le (hr.edge_bounds hi.lt).2

theorem power_mean_mono (j : ℕ) (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : t*x ≤ u) (hv : t*y ≤ v) :
    t * rad j ((x^size j + y^size j)/2) ≤ rad j ((u^size j + v^size j)/2) := by
  have ha := pow_le_pow_left₀ (mul_nonneg ht hx) hu (size j)
  have hb := pow_le_pow_left₀ (mul_nonneg ht hy) hv (size j)
  have he : 0 ≤ (x^size j+y^size j)/2 := by positivity
  have hh := mul_nonneg ht (rad_nn j he)
  apply (rad_pow j hh).symm.le.trans (rad_mono _ (pow_nonneg hh _) _)
  rw [mul_pow,pow_rad _ he]
  rw [mul_pow] at ha hb
  linarith only [ha,hb]

theorem power_mean_le (j : ℕ) (ht : 0 < t) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hx : u ≤ t*x) (hy : v ≤ t*y) :
    rad j ((u^size j + v^size j)/2) ≤ t * rad j ((x^size j + y^size j)/2) := by
  have hh := rad_mono j (show (0:ℝ) ≤ (u^size j+v^size j)/2 by positivity)
    (div_le_div_of_nonneg_right (add_le_add (pow_le_pow_left₀ hu hx (size j))
      (pow_le_pow_left₀ hv hy (size j))) (show (0:ℝ) ≤ 2 by norm_num))
  have hx' := nonneg_of_mul_nonneg_right (hu.trans hx) ht
  have hy' := nonneg_of_mul_nonneg_right (hv.trans hy) ht
  have hxy : 0 ≤ (x^size j+y^size j)/2 := by positivity
  apply hh.trans
  apply le_trans _ (rad_pow j (mul_nonneg ht.le (rad_nn j hxy))).le
  rw [mul_pow,mul_pow,mul_pow,pow_rad _ hxy,← mul_add,mul_div_assoc]


theorem RootBin.pivot_gap (h : RootBin A Y r F i) (hy : 0 < Y) (hi : Good r i)
    (hr : Reward (bins r) F E) (hb : E ≤ 2*b*size r) (hp : 0 < b) (hs : 4*b ≤ 1)
    (j : ℕ) :
    |pivot A j - Y * inc r i j| ≤ 4*b*Y := by
  have he₁ := abs_sub_le_iff.mp (edge_stable hr hi.lt.le hi.pos hy A.nnlo h.1 hb)
  have he₂ := abs_sub_le_iff.mp (edge_stable hr hi.lt (Nat.succ_pos _) hy A.hp.le h.2 hb)
  have hmin := power_mean_mono j (mul_nonneg (sub_nonneg.mpr hs) hy.le)
    (rootAt_nn r (bins r) i) (rootAt_nn r (bins r) (i+1))
    (show (1-4*b)*Y*rootAt r (bins r) i ≤ A.lo by linarith only [he₁.2])
    (show (1-4*b)*Y*rootAt r (bins r) (i+1) ≤ A.hi by linarith only [he₂.2])
  have hmax := power_mean_le j (show 0 < (1+4*b)*Y by positivity) A.nnlo A.hp.le
    (show A.lo ≤ (1+4*b)*Y*rootAt r (bins r) i by linarith only [he₁.1])
    (show A.hi ≤ (1+4*b)*Y*rootAt r (bins r) (i+1) by linarith only [he₂.1])
  change (1-4*b)*Y*inc r i j ≤ pivot A j at hmin
  change pivot A j ≤ (1+4*b)*Y*inc r i j at hmax
  have hh := mul_le_of_le_one_right (mul_pos (mul_pos (by norm_num : (0:ℝ)<4) hp) hy).le
    ((inc_mem r i j).unit hi.lt).2
  rw [abs_sub_le_iff]
  constructor <;> linarith only [hh,hmin,hmax]

theorem RootBin.advance (h : RootBin A Y r F i) (hy : 0 < Y) (hi : Good r i)
    (hr : Reward (bins r) F E) (hb : E ≤ 2*b*size r) (hp : 0 < b) (hs : 4*b ≤ 1)
    (hu : Y ≤ L) (hd : |Y - L*x| ≤ t) (j : ℕ) :
    pivot A j ≤ L ∧ |pivot A j - L*(x * inc r i j)| ≤ t + 4*b*L := by
  have he := (h.pivot_gap hy hi hr hb hp hs j).trans
    (mul_le_mul_of_nonneg_left hu (by positivity))
  have hh := (inc_mem r i j).unit hi.lt
  refine ⟨(pivot_le A j).trans ((h.upper hy hi hr).trans hu),?_⟩
  rw [← mul_assoc,← sub_add_sub_cancel (pivot A j) (Y*inc r i j),add_comm t]
  apply (abs_add_le _ _).trans (add_le_add he _)
  rw [← sub_mul,abs_mul,abs_of_nonneg hh.1]
  exact (mul_le_of_le_one_right (abs_nonneg _) hh.2).trans hd

end
end Sorting.Crown
