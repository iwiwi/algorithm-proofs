module

public import Sorting.Pooling.Charge

@[expose] public section

/-!
# Unmet demand under a transfer with at most one use per item
-/

namespace Sorting.Pooling
open Finset

noncomputable section

variable {A D : Type} [Fintype A] [Fintype D]
  {k : A → D → ℝ} {x y : A → ℝ} {q : D → ℝ} {m e : ℝ}

def move (x : A → ℝ) (k : A → D → ℝ) := fun j => ∑ i, x i*k i j
def Kernel (k : A → D → ℝ) : Prop := ∀ i, Capped (k i) 1

theorem move_value (x : A → ℝ) (k : A → D → ℝ) (w : D → ℝ) :
    value w (move x k) = value (fun i => value w (k i)) x := by
  simp only [value,move,mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

omit [Fintype D] in
theorem move_add (x y : A → ℝ) (k : A → D → ℝ) :
    move (x+y) k = move x k + move y k := by
  ext i
  simp only [move,Pi.add_apply,add_mul,sum_add_distrib]

omit [Fintype D] in
theorem move_sub (x y : A → ℝ) (k : A → D → ℝ) :
    move (x-y) k = move x k - move y k := by
  ext i
  simp only [move,Pi.sub_apply,sub_mul,sum_sub_distrib]

omit [Fintype D] in
theorem move_smul (x : A → ℝ) (k : A → D → ℝ) (r : ℝ) :
    move (r • x) k = r • move x k := by
  ext i
  simp only [move,Pi.smul_apply,smul_eq_mul,mul_assoc,mul_sum]

omit [Fintype D] in
@[simp] theorem move_zero (k : A → D → ℝ) : move 0 k = 0 := by
  ext i;simp [move]

theorem Kernel.mono (hk : Kernel k) (h : x ≤ y) : move x k ≤ move y k := fun j =>
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) ((hk i).1 j)

theorem Kernel.sum_le (hk : Kernel k) (h : ∀ i, 0 ≤ x i) : ∑ i, move x k i ≤ ∑ i, x i := by
  unfold move
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [← mul_sum]
  exact mul_le_of_le_one_right (h i) (hk i).2

theorem Kernel.mass (hk : Kernel k) (hx : Capped x m) : Capped (move x k) m :=
  ⟨fun j => sum_nonneg fun i _ => mul_nonneg (hx.1 i) ((hk i).1 j),
   (hk.sum_le hx.1).trans hx.2⟩

/-- The target missing after a transition is at most the input shortage,
even when some tags have excess stock. -/
theorem Kernel.contract (hk : Kernel k) (x y : A → ℝ) :
    loss (move x k - move y k) ≤ loss (x-y) := by
  let u i := max 0 ((x-y) i)
  have hu : ∀ i, 0 ≤ u i := fun _ => le_max_left _ _
  rw [← move_sub]
  apply le_trans _ (hk.sum_le hu)
  apply sum_le_sum
  intro i _
  exact max_le (sum_nonneg fun j _ => mul_nonneg (hu j) ((hk j).1 i))
    (hk.mono (show x-y ≤ u from fun _ => le_max_right _ _) i)

theorem Kernel.shortfall (hk : Kernel k) (hq : loss (q-move x k) ≤ e) (y : A → ℝ) :
    loss (q-move y k) ≤ e + loss (x-y) := by
  have h := loss_add (q-move x k) (move x k-move y k)
  rw [sub_add_sub_cancel] at h
  exact h.trans (add_le_add hq (hk.contract x y))

theorem loss_trim {z : A → ℝ} (hy : z ≤ y) (h : (∑ i, y i)-(∑ i, z i) ≤ m) (x : A → ℝ) :
    loss (x-z) ≤ loss (x-y)+m := by
  have he := loss_add (x-y) (y-z)
  rw [sub_add_sub_cancel,loss_of_le hy,sum_sub_distrib] at he
  exact he.trans (add_le_add le_rfl h)

theorem loss_dual (x : A → ℝ) (h : ∀ w : A → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
    value w x ≤ e) : loss x ≤ e := by
  let w := fun i => if 0 ≤ x i then (1:ℝ) else 0
  apply le_trans _ (h w (fun i => by unfold w;split <;> simp))
  apply sum_le_sum
  intro i _
  unfold w
  split
  next hi => rw [max_eq_right hi,one_mul]
  next hi => rw [max_eq_left (le_of_not_ge hi),zero_mul]

end
end Sorting.Pooling
