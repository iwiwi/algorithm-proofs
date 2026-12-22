module

public import RangeMode.PackedFirst
public import RangeMode.DeepHash

@[expose] public section

namespace RangeMode.Rise
open Probe Packed Deep

/-- Capped nondecreasing row with at most B growth per step. -/
structure Row (f : Vec) (B F : Nat) : Prop where
  mono : ∀ i j, i ≤ j → f i ≤ f j
  reach : ∀ i j, i ≤ j → f j ≤ f i + (j-i)*B
  limit : ∀ i, f i ≤ F

def rank (f : Vec) : Nat → Nat
  | 0 => 0
  | i+1 => rank f i + if f i < f (i+1) then 1 else 0

def position (f : Vec) (Q u : Nat) := threshold Q (rank f) u

theorem rank_bounds (f : Vec) {i j : Nat} (h : i ≤ j) :
    rank f i ≤ rank f j ∧ rank f j ≤ rank f i + (j-i) := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    simp [this]
  | succ j ih =>
    by_cases he : i = j+1
    · simp [he]
    obtain ⟨h₁,h₂⟩ := ih (by omega)
    rw [rank]
    split <;> omega

theorem rank_mono (f : Vec) (i j : Nat) (h : i ≤ j) : rank f i ≤ rank f j := (rank_bounds f h).1

namespace Row

variable {f : Vec} {B F : Nat}

theorem strict (h : Row f B F) {i j : Nat} (hv : f i < f j) : rank f i < rank f j := by
  induction j with
  | zero => have := h.mono 0 i (by omega); omega
  | succ j ih =>
    have hij : i ≤ j := by
      by_cases hi : j+1 ≤ i
      · have := h.mono (j+1) i hi; omega
      · omega
    have := rank_mono f _ _ hij
    rw [rank]
    split
    · omega
    · have := ih (by omega); omega

theorem rank_le (h : Row f B F) (i : Nat) : rank f i ≤ f i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have := h.mono i (i+1) (by omega)
    rw [rank]
    split <;> omega

theorem at_most (h : Row f B F) (i : Nat) : rank f i ≤ F :=
  Nat.le_trans (h.rank_le i) (h.limit i)

theorem order (h : Row f B F) (i j : Nat) : rank f i ≤ rank f j ↔ f i ≤ f j := by
  constructor
  · intro hv
    exact Nat.le_of_not_gt (fun hs => Nat.not_lt_of_le hv (h.strict hs))
  · intro hv
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      by_cases he : i+1 ≤ j
      · exact rank_mono _ _ _ he
      have hi := h.mono j i (by omega)
      have hk := ih (by have := h.mono i (i+1) (by omega); omega)
      rw [rank,ite_eq_right (by omega),Nat.add_zero]
      exact hk

theorem equal (h : Row f B F) {i j : Nat} (he : rank f i = rank f j) : f i = f j :=
  Nat.le_antisymm ((h.order i j).mp (Nat.le_of_eq he)) ((h.order j i).mp (Nat.le_of_eq he.symm))

theorem first (h : Row f B F) (i Q : Nat) :
    position f Q (rank f i) = threshold Q f (f i) := by
  apply total_congr; intro j _
  have := h.order i j
  exact congrArg bit (decide_eq_decide.mpr (by omega))

theorem same (h : Row f B F) {i Q : Nat} (hi : i < Q) :
    f (position f Q (rank f i)) = f i := by
  rw [h.first]
  have hu := (threshold_spec h.mono hi (f i)).mpr (Nat.le_refl _)
  exact Nat.le_antisymm (h.mono _ _ hu)
    ((threshold_spec h.mono (Nat.lt_of_le_of_lt hu hi) _).mp (Nat.le_refl _))

end Row

theorem pos_ok {f : Vec} {i Q : Nat} (hi : i < Q) (u : Nat) :
    position f Q u ≤ i ↔ u ≤ rank f i := threshold_spec (rank_mono f) hi u

end RangeMode.Rise
