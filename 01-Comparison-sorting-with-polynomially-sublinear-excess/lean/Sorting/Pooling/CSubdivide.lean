module

public import Sorting.Pooling.CQuantile

@[expose] public section

/-!
# Transfer through a single interval
-/

namespace Sorting.Crown
open Tourney (Band size pow_rad rad_pow)
open Finset

noncomputable section

variable {j d i : ℕ} {E : ℝ} {F : ℕ → ℝ} {A : Band} {U V : Box}

/-- The information about a tournament bin used by the cost calculation. -/
structure Slice (A : Band) (j : ℕ) (U : Box) : Prop where
  sub : U.Inside (A.parent j)
  top : U.xu = A.hi^size j
  bottom : U.xl = max (A.lo^size j) U.yl
  thick : A.hi^size j ≤ 4*(bins j:ℝ)*U.wy

theorem slice_of_mass (h : Reward (bins j) F E) (hi : i < bins j)
    (hs : U.Inside (A.parent j)) (ht : U.xu = A.hi^size j)
    (hl : U.xl = max (A.lo^size j) U.yl)
    (ha : U.area = Reward.mass (bins j) F i * (A.parent j).area) : Slice A j U := by
  have hp := bins_rpos j
  have he : (A.parent j).wy = A.hi^size j := sub_zero _
  have hb := (hs.widths (p := Reward.mass (bins j) F i) (sub_pos.mpr (h.strict hi)).le ha.ge).2
  rw [he] at hb
  have hv := (div_le_iff₀ (by positivity : 0 < (2:ℝ)*bins j)).mp (h.mass_bounds hi).1
  have hu := mul_le_mul_of_nonneg_right hv (pow_pos A.hp (size j)).le
  refine ⟨hs,ht,hl,?_⟩
  linarith only [hu,mul_le_mul_of_nonneg_left hb hp.le]

namespace Slice

theorem nonneg (h : Slice A j U) (hr : V.Inside U) :
    0 ≤ V.xl ∧ 0 ≤ V.yl := by
  have hh := hr.trans h.sub
  exact ⟨(pow_nonneg A.nnlo _).trans hh.1,hh.2.2.1⟩

theorem width (h : Slice A j U) :
    A.hi^size j ≤ 4*(bins j:ℝ)*U.wx ∨
    (A.vol j = U.wx ∧ A.hi^size j ≤ 2*A.lo^size j) := by
  rcases le_total (A.lo^size j) U.yl with ht|ht
  · left
    have he : U.wy ≤ U.wx := by
      rw [Box.wy,Box.wx,h.bottom,max_eq_right ht]
      exact sub_le_sub U.high le_rfl
    exact h.thick.trans (mul_le_mul_of_nonneg_left he (by positivity))
  · have he : A.vol j = U.wx := by
      rw [Box.wx,h.top,h.bottom,max_eq_left ht,Band.vol]
    by_cases hv : A.hi^size j ≤ 2*A.lo^size j
    · exact Or.inr ⟨he,hv⟩
    · left
      have hp := mul_le_mul_of_nonneg_right (bins_one j) U.wxp.le
      rw [Band.vol] at he
      linarith only [hv,he,hp,U.wxp]

theorem upper (h : Slice A j U) (hr : U.Retain V (25^d)) :
    A.hi^size j ≤ (25:ℝ)^d * V.xu := by
  have hn : 0 ≤ U.xl := (pow_nonneg A.nnlo _).trans h.sub.1
  have hu := le_mul_of_one_le_left hn (show 1 ≤ (25:ℝ)^d from one_le_pow₀ (by norm_num))
  have hv := mul_le_mul_of_nonneg_left hr.sub.1 (show (0:ℝ) ≤ 25^d by positivity)
  have hx := hr.left
  unfold Box.wx at hx
  linarith only [hu,hv,hx,h.top]

theorem retain (h : Slice A j U) (hr : U.Retain V (25^d)) {B D : Band}
    (hx : B.hi^size j = V.xu) (hy : D.hi^size j = V.yu)
    (hw : B.vol j = V.wx) (hw' : D.vol j = V.wy) : Retention A B D j d := by
  have hs := hr.sub.trans h.sub
  have hu : 0 ≤ 4*(bins j:ℝ) := by positivity
  refine ⟨hx.le.trans hs.2.1,hy.le.trans hs.2.2.2,by rw [hx];exact h.upper hr,?_,?_⟩
  · rw [hw',inflation,mul_assoc]
    exact h.thick.trans (mul_le_mul_of_nonneg_left hr.right hu)
  · rw [hw,inflation,mul_assoc]
    rcases h.width with hw|⟨he,hl⟩
    · exact Or.inl (hw.trans (mul_le_mul_of_nonneg_left hr.left hu))
    · exact Or.inr ⟨he.le.trans hr.left,hl⟩

end Slice

/-- Total functions for the physical outputs. The fallback is unreachable
on a valid slice. -/
def extract (j : ℕ) (x : Span) : Band :=
  if h : 0 ≤ x.lo then (Band.mk x h).unpower j else ⟨⟨0,1,zero_lt_one⟩,le_rfl⟩

theorem extract_spec (j : ℕ) (x : Span) (h : 0 ≤ x.lo) :
    (extract j x).hi^size j = x.hi ∧ (extract j x).lo^size j = x.lo ∧
    (extract j x).vol j = x.len ∧
    ∀ y : ℝ, 0 ≤ y → x.Has (y^size j) → (extract j x).Has y := by
  rw [extract,dite_eq_left h]
  let v := Band.mk x h
  exact ⟨pow_rad j v.hp.le,pow_rad j v.nnlo,v.unpower_vol j,fun _ hh => v.unpower_has _ hh⟩

theorem extract_power {A : Band} (j : ℕ) : extract j (A.power j).val = A := by
  obtain ⟨⟨x,y,hxy⟩,hx⟩ := A
  have h := hx.trans hxy.le
  simp only [extract,Band.power,Band.lo,Band.hi,dite_eq_left (pow_nonneg hx (size j)),
    Band.unpower,rad_pow j hx,rad_pow j h]

theorem extract_retention (h : Slice A j U) (hr : U.Retain V (25^d)) :
    Retention A (extract j V.xs) (extract j V.ys) j d := by
  obtain ⟨hx,hy⟩ := h.nonneg hr.sub
  have he := extract_spec j V.xs hx
  have hf := extract_spec j V.ys hy
  exact h.retain hr he.1 hf.1 he.2.2.1 hf.2.2.1

end
end Sorting.Crown
