module

public import Sorting.Pooling.Slices

@[expose] public section

/-!
# Short searches with a uniformly bounded allowance for future work
-/

namespace Sorting.Pooling
open Finset

noncomputable section


variable {B : ℝ} {s t : Span}

theorem ready_len (h : Ready B s) : s.len ≤ 1 :=
  (sub_le_self s.hi h.1).trans h.2.1

theorem floor_small (hb : 0 < B) (ht : B ≤ 1/10^40) :
    Crown.floorWidth B ≤ B := by
  have hn := Pair.margin_p hb
  have he : Pair.margin B ≤ B := by unfold Pair.margin;linarith
  exact (pow_le_of_le_one hn.le (by linarith only [ht,he]) (by decide : (200:ℕ) ≠ 0)).trans he

theorem sub_ready (hb : 0 < B) (ht : B ≤ 1/10^40) (hs : Ready B s)
    (hu : t.Inside s) (hl : B ≤ t.len) : Ready B t :=
  ⟨hs.1.trans hu.1,hu.2.trans hs.2.1,by rw [one_mul]; exact (floor_small hb ht).trans hl⟩

def load (s : Span) := (1/s.len)^theta

theorem load_unit (h : Ready B s) : 1 ≤ load s :=
  Real.one_le_rpow ((one_le_div s.pos).mpr (ready_len h)) (by unfold theta;positivity)

theorem load_small (h : 1/10^18 ≤ s.len) : load s ≤ 1+50*theta := by
  have ht : 1/s.len ≤ (2:ℝ)^60 := (div_le_iff₀ s.pos).mpr (by linarith only [h])
  exact power_two_bound (one_div_pos.mpr s.pos) ht (by norm_num [theta])
    (by norm_num [theta]) (by norm_num [theta])

theorem widen (h : Ready B s) (hb : 0 < B) (ht : B ≤ 1/10^40)
    (hu : t.Inside s) (hl : 1/10000 ≤ s.len) (hw : s.len ≤ 2^41*t.len) :
    Ready B t ∧ t.fee B theta - s.fee B theta ≤ lg t.len - lg s.len + 50*theta*B := by
  have he : 1/10^18 ≤ t.len := by linarith only [hl,hw]
  refine ⟨sub_ready hb ht h hu (by linarith only [he,ht]),?_⟩
  have h₁ := load_small he
  have h₂ := load_unit h
  unfold Span.fee Span.price
  unfold load at *
  linarith only [mul_le_mul_of_nonneg_left h₁ hb.le,mul_le_mul_of_nonneg_left h₂ hb.le]

end
end Sorting.Pooling
