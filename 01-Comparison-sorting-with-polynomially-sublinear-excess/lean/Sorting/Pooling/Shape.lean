module

public import Sorting.Pooling.Four
public import Sorting.Pooling.Segment

@[expose] public section

/-!
# Center weights that survive translations of both endpoints
-/

namespace Sorting.Pooling.Fold
open Finset

noncomputable section


def shrink (j : ℕ) := ((j:ℝ)+1)/10^5
def Center (j : ℕ) (c : ℝ) : Prop :=
  19/1000+shrink j ≤ c ∧ c ≤ 473/1000-shrink j ∧
    (c ≤ top/2-shrink j ∨ top/2+shrink j ≤ c)
instance (j : ℕ) (c : ℝ) : Decidable (Center j c) := by unfold Center;infer_instance

def field (j : ℕ) (c : ℝ) := shape c - shrink j

variable {j : ℕ} {c d h : ℝ}

theorem shrink_p (j : ℕ) : 0 < shrink j := by unfold shrink;positivity
theorem shrink_next (j : ℕ) : shrink (j+1) = shrink j+1/10^5 := by
  unfold shrink
  rw [Nat.cast_succ];ring

theorem Center.range (hc : Center j c) : 19/1000 ≤ c ∧ c ≤ 473/1000 := by
  constructor <;> linarith only [hc.1,hc.2.1,shrink_p j]

theorem Center.unit (hc : Center j c) : In01 (field j c) := by
  have hs := shrink_p j
  unfold field shape
  split
  next h =>
    have hl := hc.2.2.resolve_right (by linarith)
    constructor <;> linarith only [hc.1,hc.2.1,hs,hl,show top = 495/1000 by rfl]
  next h =>
    have h₁ : shrink j ≤ min (top/4) (top-c) := by
      have hl := hc.2.2.resolve_left (by linarith)
      apply le_min <;> linarith only [hc.1,hc.2.1,hl,show top = 495/1000 by rfl]
    have h₂ : 0 ≤ min (top/8) (top-c) := by
      unfold top
      apply le_min <;> linarith only [hc.2.1,hs]
    unfold tail
    constructor
    · linarith only [h₁,h₂]
    · linarith only [min_le_left (top/4) (top-c),min_le_left (top/8) (top-c),hs,
        show top = 495/1000 by rfl]

theorem slide (hc : Center (j+1) c) (hd : |d-c| ≤ 1/10^6) :
    Center j d ∧ field (j+1) c ≤ field j d := by
  obtain ⟨h₁,h₂,h₃⟩ := hc
  rw [shrink_next] at h₁ h₂ h₃
  obtain ⟨he,hf⟩ := abs_le.mp hd
  have hp := shrink_p j
  refine ⟨⟨by linarith,by linarith,h₃.imp (fun h => by linarith) (fun h => by linarith)⟩,?_⟩
  unfold field shape
  rw [shrink_next]
  rcases h₃ with h|h
  · rw [ite_eq_left (by linarith : c ≤ top/2),ite_eq_left (by linarith : d ≤ top/2)]
    linarith
  rw [ite_eq_right (by linarith : ¬c ≤ top/2),ite_eq_right (by linarith : ¬d ≤ top/2)]
  have hg (x : ℝ) : min x (top-c) ≤ min x (top-d) + 1/10^6 := by
    rw [←min_add_add_right]
    exact le_min (by linarith only [min_le_left x (top-c)]) (by linarith only [hf,min_le_right x (top-c)])
  unfold tail
  linarith only [hg (top/4),hg (top/8)]

theorem initial (hc : Center 0 c) {l : ℝ} (hl : 1/10^11 ≤ l) (hu : l ≤ 1/10^8) :
    field 0 c ≤ ∑ q ∈ scales l, quota c l (bins q) := by
  have hh := pool_lower (c := c) (by linarith only [hc.range.1])
    (by unfold top;linarith only [hc.range.2]) hl hu
  apply le_trans _ hh
  unfold field shrink
  push_cast
  linarith

end
end Sorting.Pooling.Fold
