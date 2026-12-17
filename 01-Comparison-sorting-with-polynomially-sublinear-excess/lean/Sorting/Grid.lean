module

public import Sorting.Round
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Grid rounding and padding a binary search
-/

namespace Sorting
noncomputable section

/-- The grid includes both endpoints. Reversed pairs never represent
pending items, but counting them simplifies the cardinality bound. -/
abbrev Cell (G : ℕ) := Fin (G+1) × Fin (G+1)

namespace Cell
variable {G : ℕ} {w : ℝ}

def lo (u : Cell G) (w : ℝ) : ℝ := (u.1.val : ℝ)*w
def hi (u : Cell G) (w : ℝ) : ℝ := (u.2.val : ℝ)*w
def len (u : Cell G) (w : ℝ) : ℝ := u.hi w - u.lo w

@[simp] theorem stop (u : Cell G) (w : ℝ) : u.lo w + u.len w = u.hi w := by
  simp [len]

def full (G : ℕ) : Cell G := (0,Fin.last G)

@[simp] theorem full_lo (G : ℕ) (w : ℝ) : (full G).lo w = 0 := by simp [full,lo]
@[simp] theorem full_len (G : ℕ) (w : ℝ) : (full G).len w = G*w := by
  simp [full,len,hi,lo]

theorem lo_nn (u : Cell G) (hw : 0 < w) : 0 ≤ u.lo w :=
  mul_nonneg (Nat.cast_nonneg _) hw.le

theorem hi_le (u : Cell G) (hw : 0 < w) : u.hi w ≤ G*w := by
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt_succ u.2.isLt)) hw.le

theorem len_le (u : Cell G) (hw : 0 < w) : u.len w ≤ G*w :=
  (sub_le_self _ (u.lo_nn hw)).trans (u.hi_le hw)

theorem cover {a D : ℝ} (hw : 0 < w) (ha : 0 ≤ a) (hd : 0 ≤ D) (h : a+D ≤ G*w) :
    ∃ u : Cell G, u.lo w ≤ a ∧ a+D ≤ u.hi w ∧ D ≤ u.len w ∧ u.len w ≤ D + 2*w := by
  have h1 : (⌊a/w⌋₊:ℝ) ≤ a/w := Nat.floor_le (by positivity)
  have h2 : (a+D)/w ≤ (G:ℝ) := (div_le_iff₀ hw).mpr h
  have hi : ⌊a/w⌋₊ ≤ G := Nat.cast_le.mp (h1.trans ((div_le_div_of_nonneg_right
    (le_add_of_nonneg_right hd) hw.le).trans h2))
  have hj : ⌈(a+D)/w⌉₊ ≤ G := Nat.ceil_le.mpr h2
  have h3 := (le_div_iff₀ hw).mp h1
  have h4 := (div_le_iff₀ hw).mp (Nat.le_ceil ((a+D)/w))
  have h5 := (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one (a/w))
  have h6 := (lt_div_iff₀ hw).mp
    (show (⌈(a+D)/w⌉₊:ℝ) - 1 < (a+D)/w from by
      linarith [Nat.ceil_lt_add_one (show 0 ≤ (a+D)/w by positivity)])
  refine ⟨(⟨_,Nat.lt_succ_of_le hi⟩,⟨_,Nat.lt_succ_of_le hj⟩),h3,h4,?_⟩
  dsimp only [len,Cell.hi,lo]
  constructor <;> linarith

end Cell

theorem ln2_half : (1:ℝ)/2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
  rw [Real.log_inv] at h
  linarith

theorem lg_pad {D E w X : ℝ} (hD : 0 < D) (hE : 0 < E) (hX : 0 < X)
    (h : E ≤ D+2*w) (hw : X*w ≤ D) : lg E ≤ lg D + 4/X := by
  rw [add_comm, ← sub_le_iff_le_add,lg,lg,← Real.logb_div hE.ne' hD.ne',Real.logb]
  apply (div_le_iff₀ (by linarith [ln2_half] : 0 < Real.log 2)).mpr
  apply (Real.log_le_sub_one_of_pos (div_pos hE hD)).trans
  have h₁ : E/D - 1 ≤ 2/X := by
    rw [sub_le_iff_le_add,div_le_iff₀ hD]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left h hX.le]
  apply h₁.trans
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith [ln2_half]) hX.le

theorem lg_ceil_pow {E : ℝ} (hE : 0 < E) : E ≤ (2:ℝ)^⌈lg E⌉₊ := by
  apply (Real.logb_le_logb (by norm_num : (1:ℝ) < 2) hE (by positivity : 0 < (2:ℝ)^⌈lg E⌉₊)).mp
  change lg E ≤ lg _
  rw [lg_two_pow]
  exact Nat.le_ceil _

def finishCost (D : ℝ) (m : ℕ) := ⌈lg (D + m + 1)⌉₊

theorem finishCost_le {D w X : ℝ} {m : ℕ} (hD : 0 < D) (hX : 0 < X)
    (hw : X*w ≤ D) (hm : m+1 ≤ w) :
    (finishCost D m : ℝ) ≤ lg D + 4/X + 1 := by
  have hE : 1 ≤ D + m + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  exact (Nat.ceil_lt_add_one (lg_nonneg hE)).le.trans
    (add_le_add_left (lg_pad hD (by positivity) hX (by linarith [Nat.cast_nonneg (α := ℝ) m]) hw) _)

end
end Sorting
