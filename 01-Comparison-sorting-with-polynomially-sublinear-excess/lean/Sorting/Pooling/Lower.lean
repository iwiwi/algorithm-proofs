module

public import Sorting.Pooling.Logs

@[expose] public section

/-!
# A lower bound independent of the starting dyadic scale
-/

namespace Sorting.Pooling.Fold
open Finset

noncomputable section


def top : ℝ := 495/1000
def tail (v : ℝ) := min (top/4) v + 1/2 * min (top/8) v
def shape (c : ℝ) := if c ≤ top/2 then 7/8*c else tail (top-c)

theorem top_p : 0 < top := by norm_num [top]

/-- A dyadic term provides credit proportional to the accessible part of the interval. -/
structure Term (c D r : ℝ) : Prop where
  nn : 0 ≤ r
  cap : ∀ z, z ≤ D → z ≤ c-D → z ≤ top-c → z ≤ top-2*D →
    4*D*z ≤ r*(c+D) ∧ 4*D*z ≤ r*top

variable {c x y z r D a b d e : ℝ}

theorem Term.full (h : Term c D r) (hc : c ≤ top/2) (hd : D ≤ c/2) :
    4*D^2 ≤ r*(3*c/2) := by
  have := top_p
  have hh := (h.cap D le_rfl (by linarith) (by linarith) (by linarith)).1
  linarith only [hh,mul_le_mul_of_nonneg_left hd h.nn]

theorem cubic (hc : 0 ≤ c) (hd : c/2 ≤ D) (hu : D ≤ c) :
    7/8*c*c*(c+D) ≤ 4*D*(c-D)*c + 7/8*D^2*(c+D) := by
  have he : 7/8*(c+D)^2 ≤ 4*D*c := by
    linarith only [mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hu),
      mul_le_mul_of_nonneg_left hd hc,sq_nonneg c]
  linarith only [mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hu)]

theorem left_half (hp : 0 < c) (hc : c ≤ top/2) (hd : c/2 ≤ D) (hu : D ≤ c)
    (h₀ : Term c D a) (h₁ : Term c (D/2) b) (h₂ : Term c (D/4) d) (h₃ : Term c (D/8) e) :
    7/8*c ≤ a+b+d+e := by
  have he := (h₀.cap (c-D) (by linarith) le_rfl (by linarith) (by linarith)).1
  have hv : 7/8*D^2 ≤ (b+d+e)*c := by
    linarith only [h₁.full hc (by linarith),h₂.full hc (by linarith),h₃.full hc (by linarith)]
  have ht : 0 < c+D := by linarith
  apply (mul_le_mul_iff_of_pos_right (mul_pos hp ht)).mp
  linarith only [cubic hp.le hd hu,mul_le_mul_of_nonneg_right hv ht.le,
    mul_le_mul_of_nonneg_right he hp.le]

def saved (D y : ℝ) := D*min D y

theorem saved_mono (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : x ≤ z) :
    saved x y ≤ saved z y :=
  mul_le_mul hz (min_le_min hz le_rfl) (le_min hx hy) (hx.trans hz)

theorem saved_gap (hx : 0 ≤ x) (_hy : 0 ≤ y) (hz : x ≤ z) :
    saved z y - saved x y ≤ z^2 - x^2 := by
  unfold saved
  rcases le_total y x with h|h
  · rw [min_eq_right h,min_eq_right (h.trans hz)]
    linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hz),
      mul_nonneg (hx.trans hz) (sub_nonneg.mpr hz)]
  · rw [min_eq_left h]
    linarith only [mul_le_mul_of_nonneg_left (min_le_left z y) (hx.trans hz)]

theorem Term.right (h : Term c D r) (hd : D ≤ c/2) :
    4*saved D (top-c) ≤ r*top := by
  have he := min_le_left D (top-c)
  have hv := min_le_right D (top-c)
  unfold saved
  linarith only [(h.cap _ he (by linarith only [he,hd]) hv (by linarith only [hv,hd])).2]


theorem right_half (hc : top/2 ≤ c) (hc' : c ≤ top) (hd : top/4 ≤ D) (hu : D ≤ top/2)
    (h₀ : Term c D a) (h₁ : Term c (D/2) b) (h₂ : Term c (D/4) d) :
    tail (top-c) ≤ a+b+d := by
  have ht := top_p
  have hp : 0 < D := by linarith
  have hq := sub_nonneg.mpr hc'
  have he : tail (top-c)*top = 4*(saved (top/4) (top-c)+saved (top/8) (top-c)) := by
    unfold tail saved
    ring
  apply (mul_le_mul_iff_of_pos_right ht).mp
  rw [he]
  rcases le_total D (c/2) with h|h
  · have h₁' := saved_mono (by positivity) hq hd
    have h₂' := saved_mono (by positivity) hq (show top/8 ≤ D/2 by linarith)
    linarith only [h₁',h₂',h₀.right h,h₁.right (by linarith),mul_nonneg h₂.nn ht.le]
  · have ha := (h₀.cap (top/2-D) (by linarith) (by linarith) (by linarith) (by linarith)).2
    have hb := saved_gap (by positivity) hq (show D/2 ≤ top/4 by linarith)
    have hd' := saved_gap (by positivity) hq (show D/4 ≤ top/8 by linarith)
    have hm : (top/4)^2-(D/2)^2+((top/8)^2-(D/4)^2) ≤ D*(top/2-D) := by
      linarith only [mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hu),
        mul_nonneg ht.le (sub_nonneg.mpr hu)]
    linarith only [ha,hb,hd',hm,h₁.right (by linarith),h₂.right (by linarith)]

theorem four_terms (hc : 0 < c) (hc' : c ≤ top)
    (hd : min c (top/2)/2 ≤ D) (hu : D ≤ min c (top/2))
    (h₀ : Term c D a) (h₁ : Term c (D/2) b) (h₂ : Term c (D/4) d) (h₃ : Term c (D/8) e) :
    shape c ≤ a+b+d+e := by
  rw [shape]
  split
  next h => rw [min_eq_left h] at hd hu; exact left_half hc h hd hu h₀ h₁ h₂ h₃
  next h =>
    have hh := le_of_not_ge h
    rw [min_eq_right hh] at hd hu
    exact (right_half hh hc' (by linarith) hu h₀ h₁ h₂).trans (le_add_of_nonneg_right h₃.nn)


end
end Sorting.Pooling.Fold
