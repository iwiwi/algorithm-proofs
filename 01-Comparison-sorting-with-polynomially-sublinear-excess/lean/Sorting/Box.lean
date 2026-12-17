module

public import Sorting.Grid

@[expose] public section

/-!
# Rectangles with one order relation

The larger item is x and the smaller item is y. Endpoints are projections
of the closed feasible set. The formula for area excludes the triangle
where y is larger than x.
-/

namespace Sorting
noncomputable section

structure Box where
  xl : ℝ
  xu : ℝ
  yl : ℝ
  yu : ℝ
  xlt : xl < xu
  ylt : yl < yu
  low : yl ≤ xl
  high : yu ≤ xu

namespace Box

variable (A : Box) {B C : Box} {x y t : ℝ}

def wx := A.xu - A.xl
def wy := A.yu - A.yl
def overlap := max (A.yu - A.xl) 0
def area := A.wx*A.wy - A.overlap^2 / 2
def Separate := A.yu ≤ A.xl

def Has (x y : ℝ) := A.xl ≤ x ∧ x ≤ A.xu ∧ A.yl ≤ y ∧ y ≤ A.yu ∧ y ≤ x

/-- The second box contains the first in both coordinates. -/
def Inside (B : Box) :=
  B.xl ≤ A.xl ∧ A.xu ≤ B.xu ∧ B.yl ≤ A.yl ∧ A.yu ≤ B.yu

theorem wxp : 0 < A.wx := sub_pos.mpr A.xlt
theorem wyp : 0 < A.wy := sub_pos.mpr A.ylt
theorem product_pos : 0 < A.wx*A.wy := mul_pos A.wxp A.wyp
theorem onn : 0 ≤ A.overlap := le_max_right _ _
theorem o_le_x : A.overlap ≤ A.wx :=
  max_le (sub_le_sub A.high le_rfl) A.wxp.le
theorem o_le_y : A.overlap ≤ A.wy :=
  max_le (sub_le_sub le_rfl A.low) A.wyp.le

theorem area_low : A.wx*A.wy/2 ≤ A.area := by
  unfold area
  have h := mul_le_mul A.o_le_x A.o_le_y A.onn A.wxp.le
  linarith

theorem area_high : A.area ≤ A.wx*A.wy := sub_le_self _ (by positivity)
theorem ap : 0 < A.area := (half_pos A.product_pos).trans_le A.area_low

theorem area_sep (h : A.Separate) : A.area = A.wx*A.wy := by
  simp only [area,overlap,max_eq_right (sub_nonpos.mpr h)]
  ring

theorem inside_refl : A.Inside A := ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩

variable {A}

theorem Inside.trans (h : A.Inside B) (h' : B.Inside C) : A.Inside C :=
  ⟨h'.1.trans h.1,h.2.1.trans h'.2.1,h'.2.2.1.trans h.2.2.1,h.2.2.2.trans h'.2.2.2⟩

theorem Inside.wx_le (h : A.Inside B) : A.wx ≤ B.wx := sub_le_sub h.2.1 h.1
theorem Inside.wy_le (h : A.Inside B) : A.wy ≤ B.wy := sub_le_sub h.2.2.2 h.2.2.1

theorem Inside.widths (h : A.Inside B) {p : ℝ} (hp : 0 ≤ p) (hv : p*B.area ≤ A.area) :
    (p/2)*B.wx ≤ A.wx ∧ (p/2)*B.wy ≤ A.wy := by
  have h' := (mul_le_mul_of_nonneg_left B.area_low hp).trans (hv.trans A.area_high)
  constructor
  · apply (mul_le_mul_iff_of_pos_right B.wyp).mp
    linarith [mul_le_mul_of_nonneg_left h.wy_le A.wxp.le]
  · apply (mul_le_mul_iff_of_pos_left B.wxp).mp
    linarith [mul_le_mul_of_nonneg_right h.wx_le A.wyp.le]

variable (A)

/-- Simultaneously reverse the real axis and interchange the variables. -/
def flip : Box := ⟨-A.yu,-A.yl,-A.xu,-A.xl, neg_lt_neg A.ylt, neg_lt_neg A.xlt,
  neg_le_neg A.high,neg_le_neg A.low⟩

@[simp] theorem flip_flip : A.flip.flip = A := by simp [flip]
@[simp] theorem flip_wx : A.flip.wx = A.wy := by simp only [wx,wy,flip,neg_sub_neg]
@[simp] theorem flip_wy : A.flip.wy = A.wx := by simp only [wx,wy,flip,neg_sub_neg]
@[simp] theorem flip_area : A.flip.area = A.area := by
  simp only [area,wx,wy,overlap,flip,neg_sub_neg]
  rw [mul_comm]

theorem flip_has (h : A.Has x y) : A.flip.Has (-y) (-x) :=
  ⟨neg_le_neg h.2.2.2.1,neg_le_neg h.2.2.1,neg_le_neg h.2.1,
    neg_le_neg h.1,neg_le_neg h.2.2.2.2⟩

theorem flip_inside (h : A.Inside B) : A.flip.Inside B.flip :=
  ⟨neg_le_neg h.2.2.2,neg_le_neg h.2.2.1,neg_le_neg h.2.1,neg_le_neg h.1⟩

def upper (t : ℝ) (ht : A.xl < t ∧ t < A.xu) : Box :=
  ⟨t,A.xu,A.yl,A.yu,ht.2,A.ylt,A.low.trans ht.1.le,A.high⟩

def lower (t : ℝ) (ht : A.xl < t ∧ t < A.xu) : Box :=
  ⟨A.xl,t,A.yl,min A.yu t,ht.1,lt_min A.ylt (A.low.trans_lt ht.1),A.low,min_le_right _ _⟩

variable {A} (ht : A.xl < t ∧ t < A.xu)

theorem upper_sub : (A.upper t ht).Inside A := ⟨ht.1.le,le_rfl,le_rfl,le_rfl⟩
theorem lower_sub : (A.lower t ht).Inside A := ⟨le_rfl,ht.2.le,le_rfl,min_le_left _ _⟩

theorem upper_has (h : A.Has x y) (hh : t ≤ x) : (A.upper t ht).Has x y :=
  ⟨hh,h.2⟩

theorem lower_has (h : A.Has x y) (hh : x ≤ t) : (A.lower t ht).Has x y :=
  ⟨h.1,hh,h.2.2.1,le_min h.2.2.2.1 (h.2.2.2.2.trans hh),h.2.2.2.2⟩

theorem area_split : (A.upper t ht).area + (A.lower t ht).area = A.area := by
  simp only [area,wx,wy,overlap,upper,lower]
  rcases le_total t A.yu with h|h
  · rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h),
      max_eq_left (sub_nonneg.mpr ht.1.le),max_eq_left (sub_nonneg.mpr (ht.1.le.trans h))]
    ring
  · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h)]
    ring

/-- The upper tail of the larger coordinate is at least the uniform tail. -/
theorem upper_width : (A.upper t ht).wx * A.area ≤ (A.upper t ht).area * A.wx := by
  let U := A.upper t ht
  have ho : U.overlap ≤ A.overlap := max_le_max (sub_le_sub le_rfl ht.1.le) le_rfl
  have hr : U.overlap * A.wx ≤ A.overlap * U.wx := by
    rcases le_total t A.yu with h|h
    · have h' := mul_nonneg (sub_nonneg.mpr ht.1.le) (sub_nonneg.mpr A.high)
      dsimp only [U,overlap,upper,wx]
      rw [max_eq_left (sub_nonneg.mpr h),max_eq_left (sub_nonneg.mpr (ht.1.le.trans h))]
      linarith
    · have he : U.overlap = 0 := max_eq_right (sub_nonpos.mpr h)
      rw [he,zero_mul]
      exact mul_nonneg A.onn U.wxp.le
  have h := mul_le_mul hr ho U.onn (mul_nonneg A.onn U.wxp.le)
  change U.wx*A.area ≤ U.area*A.wx
  have he : U.wy = A.wy := rfl
  rw [area,area,he]
  linarith

variable (A)

def tail (t : ℝ) := (A.xu - t)*A.wy - (max (A.yu-t) 0)^2/2

/-- A cut giving any prescribed strict volume fraction exists. -/
theorem quantile {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    ∃ (t : ℝ) (ht : A.xl < t ∧ t < A.xu),
      (A.upper t ht).area = p*A.area ∧ (A.lower t ht).area = (1-p)*A.area ∧
      (A.upper t ht).wx ≤ p*A.wx := by
  have hc : Continuous A.tail := by unfold tail; fun_prop
  have he : A.tail A.xu = 0 := by
    simp [tail,max_eq_right (sub_nonpos.mpr A.high)]
  have hl : A.tail A.xl = A.area := rfl
  obtain ⟨t,ht,h⟩ := intermediate_value_Ioo' A.xlt.le hc.continuousOn
    (show p*A.area ∈ Set.Ioo (A.tail A.xu) (A.tail A.xl) from
      ⟨he.symm ▸ mul_pos hp A.ap,hl.symm ▸ mul_lt_of_lt_one_left A.ap hp'⟩)
  have hu : (A.upper t ht).area = p*A.area := h
  refine ⟨t,ht,hu,?_,?_⟩
  · linarith [area_split ht]
  · have hh := upper_width ht
    rw [hu] at hh
    apply (mul_le_mul_iff_of_pos_right A.ap).mp
    linarith

end Box
end
end Sorting
