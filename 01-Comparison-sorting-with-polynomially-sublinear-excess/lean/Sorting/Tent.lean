module

public import Sorting.Samples

@[expose] public section

/-!
# Targets for the coarse endpoint searches

Disjoint subintervals of the supports of finite triangular functions
give a uniform lower bound on the smoothed value.
-/

namespace Sorting.Tourney
noncomputable section
open Finset

variable {α : Type}

def density (fresh : Bool) : ℝ := if fresh then 1/2100 else 1/150000
def leftEdge (fresh : Bool) : ℝ := if fresh then 2/5 else 1/40

theorem density_pos (fresh) : 0 < density fresh := by cases fresh <;> norm_num [density]

def peak (δ a x : ℝ) := max (1-(1/(2*δ))*|x-a|) 0

structure Garden (u : Finset α) (f : α → ℝ) (δ : ℝ) (fresh : Bool) : Prop where
  pos : 0 < δ
  small : δ ≤ 1/1000
  dense : density fresh ≤ u.card*δ
  sep : Spaced u f (2*δ)
  range : ∀ i ∈ u, leftEdge fresh ≤ f i ∧ f i ≤ 85/100

variable {fresh : Bool} {δ x y z a : ℝ} {u : Finset α} {f : α → ℝ}

theorem peak_unit (h : 0 < δ) (a x : ℝ) : In01 (peak δ a x) :=
  ⟨le_max_right _ _,max_le (sub_le_self _ (by positivity)) zero_le_one⟩

theorem peak_lower (h : 0 < δ) (he : |x-a| ≤ δ) : 1/2 ≤ peak δ a x := by
  apply le_trans _ (le_max_left _ _)
  rw [one_div (2*δ),inv_mul_eq_div,le_sub_iff_add_le,← le_sub_iff_add_le',
    div_le_iff₀ (by positivity)]
  linarith only [he]

theorem peak_zero (h : 0 < δ) (he : 2*δ ≤ |x-a|) : peak δ a x = 0 := by
  unfold peak
  rw [one_div,inv_mul_eq_div,max_eq_right]
  exact sub_nonpos.mpr ((one_le_div (by positivity)).mpr he)

theorem peak_lip (h : 0 < δ) (x y a : ℝ) :
    peak δ a x - peak δ a y ≤ (1/(2*δ))*|x-y| := by
  apply (le_abs_self _).trans
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rw [sub_sub_sub_cancel_left,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < 1/(2*δ))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (abs_abs_sub_abs_le_abs_sub _ _).trans_eq (by rw [sub_sub_sub_cancel_right,abs_sub_comm])

namespace Garden
variable (h : Garden u f δ fresh)
include h

theorem members : u.Nonempty := by
  apply card_pos.mp
  by_contra! hu
  have he := h.dense
  rw [show u.card = 0 by omega,Nat.cast_zero,zero_mul] at he
  exact (density_pos fresh).not_ge he

def reward (h : Garden u f δ fresh) (x : ℝ) := u.sup' h.members (fun i => peak δ (f i) x)

theorem reward_at (x : ℝ) : ∃ i ∈ u, h.reward x = peak δ (f i) x :=
  exists_mem_eq_sup' h.members _

theorem above {i : α} (hi : i ∈ u) (x : ℝ) : peak δ (f i) x ≤ h.reward x :=
  le_sup' (fun i => peak δ (f i) x) hi

theorem reward_diff (x y : ℝ) : h.reward x - h.reward y ≤ (1/(2*δ))*|x-y| := by
  obtain ⟨i,hi,he⟩ := h.reward_at x
  rw [he]
  exact (sub_le_sub_left (h.above hi y) _).trans (peak_lip h.pos x y _)

theorem test : TestFn h.reward (1/(2*δ)) := by
  have hp := h.pos
  refine ⟨by positivity,?_,?_⟩
  · intro x _
    obtain ⟨i,_,he⟩ := h.reward_at x
    rw [he];exact peak_unit hp _ _
  · intro x y _ _
    rw [abs_sub_le_iff]
    exact ⟨h.reward_diff _ _,by rw [abs_sub_comm];exact h.reward_diff _ _⟩

theorem nearby (he : 0 < h.reward x) : ∃ i ∈ u, |x-f i| ≤ 2*δ := by
  obtain ⟨i,hi,hh⟩ := h.reward_at x
  refine ⟨i,hi,?_⟩
  by_contra! hn
  rw [hh,peak_zero h.pos hn.le] at he
  exact lt_irrefl _ he

end Garden
end
end Sorting.Tourney
