module

public import Sorting.Pooling.Separate
public import Sorting.Log

@[expose] public section

/-!
# The geometry of a matched pair

The short item is the larger of the two in the oriented coordinates.
The first comparison chooses the orientation.
-/

namespace Sorting.Pooling
noncomputable section

namespace Pair

def offset (s a : Span) := s.lo - a.lo
def volume (s a : Span) := s.len * (offset s a + s.len/2)
def goodVol (s a : Span) (T : ℝ) := T * (offset s a + T/2)
def reach (s a : Span) (T b : ℝ) := ((1+2*b)/2) * (offset s a + T/2)

/-- Robust conditions on the known endpoints. T is the discounted dyadic
length. Only ratios of areas enter the last three tests. -/
structure Aligned (s a : Span) (T b : ℝ) : Prop where
  tp : 0 < T
  bp : 0 < b
  small : b ≤ 1/1000
  gap : 53*T/100 ≤ offset s a
  high : s.hi ≤ a.hi
  wide : 3*T/2 ≤ s.len
  start : 2*volume s a ≤ (1+b/1000)*(a.len*s.len)
  low : (1+999*b/1000)*(a.len*s.len) ≤ 4*goodVol s a T
  upper : 4*goodVol s a T ≤ (1+1001*b/1000)*(a.len*s.len)

namespace Aligned

variable {s a : Span} {T b : ℝ} (h : Aligned s a T b)
include h

theorem offset_pos : 0 < offset s a := by linarith only [h.tp,h.gap]
theorem reach_lb : T/2 ≤ reach s a T b := by
  unfold reach
  linarith only [h.tp,h.gap,mul_nonneg h.bp.le
    (show 0 ≤ offset s a + T/2 by linarith only [h.tp,h.gap])]
theorem reach_lt : reach s a T b < offset s a := by
  unfold reach
  linarith only [h.tp,h.gap,mul_le_mul_of_nonneg_right h.small
    (show 0 ≤ offset s a + T/2 by linarith only [h.tp,h.gap])]
theorem rpos : 0 < reach s a T b := (half_pos h.tp).trans_le h.reach_lb

theorem lo : a.lo < s.lo := sub_pos.mp h.offset_pos
theorem middle : s.lo + T < s.hi := by
  have hw := h.wide
  unfold Span.len at hw
  linarith only [hw,h.tp]
theorem left : a.lo + reach s a T b < s.lo := by
  have he := h.reach_lt
  unfold offset at he
  linarith only [he]

/-- The first failure. -/
def first (h : Aligned s a T b) : Box :=
  ⟨s.lo+T,s.hi,a.lo,s.hi,h.middle,h.lo.trans s.lt,
   h.lo.le.trans (le_add_of_nonneg_right h.tp.le),le_rfl⟩

/-- The second failure, after the desired lower-side short cut. -/
def second (h : Aligned s a T b) : Box :=
  ⟨s.lo,s.lo+T,a.lo+reach s a T b,s.lo+T,lt_add_of_pos_right _ h.tp,
   h.left.trans (lt_add_of_pos_right _ h.tp),h.left.le,le_rfl⟩

/-- Both cuts went to the desired side. -/
def hitS (h : Aligned s a T b) : Span := ⟨s.lo,s.lo+T,lt_add_of_pos_right _ h.tp⟩
def hitA (h : Aligned s a T b) : Span :=
  ⟨a.lo,a.lo+reach s a T b,lt_add_of_pos_right _ h.rpos⟩

theorem first_area : h.first.area = volume s a - goodVol s a T := by
  simp only [first,Box.area,Box.wx,Box.wy,Box.overlap,volume,goodVol,offset,Span.len,
    max_eq_left (sub_nonneg.mpr h.middle.le)]
  ring

theorem second_area : h.second.area = ((1-2*b)/2) * goodVol s a T := by
  simp only [second,Box.area,Box.wx,Box.wy,Box.overlap,goodVol,reach,offset]
  rw [max_eq_left (sub_nonneg.mpr (le_add_of_nonneg_right h.tp.le))]
  ring

theorem hit_len : h.hitS.len = T ∧ h.hitA.len = reach s a T b := by
  simp [hitS,hitA,Span.len]
theorem hit_area : h.hitS.len * h.hitA.len = ((1+2*b)/2) * goodVol s a T := by
  rw [h.hit_len.1,h.hit_len.2,goodVol,reach]
  ring

theorem first_size : T/2 ≤ h.first.wx ∧ T/2 ≤ h.first.wy := by
  have hw := h.wide
  unfold Span.len at hw
  simp only [first,Box.wx,Box.wy]
  constructor <;> linarith only [hw,h.tp,h.lo]
theorem second_size : T/2 ≤ h.second.wx ∧ T/2 ≤ h.second.wy := by
  simp only [second,Box.wx,Box.wy]
  constructor <;> linarith only [h.tp,h.left]

theorem first_inside : h.first.xs.Inside s ∧ h.first.ys.Inside a :=
  ⟨⟨le_add_of_nonneg_right h.tp.le,le_rfl⟩,le_rfl,h.high⟩
theorem second_inside : h.second.xs.Inside s ∧ h.second.ys.Inside a :=
  ⟨⟨le_rfl,h.middle.le⟩,le_add_of_nonneg_right h.rpos.le,h.middle.le.trans h.high⟩
theorem hit_inside : h.hitS.Inside s ∧ h.hitA.Inside a :=
  ⟨⟨le_rfl,h.middle.le⟩,le_rfl,(h.left.trans s.lt).le.trans h.high⟩

theorem first_bound : 4*h.first.area ≤ (1-997*b/1000)*(s.len*a.len) := by
  rw [h.first_area]
  have he := mul_pos h.bp (mul_pos s.pos a.pos)
  linarith only [h.start,h.low,he]

theorem second_bound : 8*h.second.area ≤ (1-997*b/1000)*(s.len*a.len) := by
  rw [h.second_area]
  have he := mul_pos h.bp (mul_pos s.pos a.pos)
  have hf := mul_nonneg (sq_nonneg b) (mul_pos s.pos a.pos).le
  have hh := mul_le_mul_of_nonneg_left h.upper (show 0 ≤ 1-2*b by linarith only [h.small])
  linarith only [hh,he,hf]

theorem hit_bound : 8*(h.hitS.len*h.hitA.len) ≤ (1+3004*b/1000)*(s.len*a.len) := by
  rw [h.hit_area]
  have he := mul_pos h.bp (mul_pos s.pos a.pos)
  have hf := mul_le_mul_of_nonneg_left h.small he.le
  have hh := mul_le_mul_of_nonneg_left h.upper (show 0 ≤ 1+2*b by linarith only [h.bp])
  linarith only [hh,he,hf]

end Aligned
end Pair
end
end Sorting.Pooling
