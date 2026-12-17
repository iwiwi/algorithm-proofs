module

public import Sorting.Pooling.Field

@[expose] public section

/-!
# A midpoint displacement acts bijectively on the underlying lattice
-/

namespace Sorting.Pooling.Fold
open Finset

noncomputable section


def sign (b : Bool) : ℝ := if b then 1 else -1
def jump (b : Bool) (j : ℕ) (e : ℝ) := sign b*2^(j+1)*e
def drift (b : Bool) (j : ℕ) (l e : ℝ) := -(sign b*l/2^(j+2)) + e/2
def span (l : ℝ) (j : ℕ) := l/2^j
def lo (c l : ℝ) (j : ℕ) := c-span l j/2
def hi (c l : ℝ) (j : ℕ) := c+span l j/2

theorem sign_pos : sign true = 1 := rfl
theorem sign_neg : sign false = -1 := rfl

theorem jump_inj (b : Bool) (j : ℕ) : Function.Injective (jump b j) :=
  fun _ _ h => mul_left_cancel₀ (mul_ne_zero (by cases b <;> norm_num [sign])
    (by positivity : (2:ℝ)^(j+1) ≠ 0)) h

theorem low_edges (c l e : ℝ) (j : ℕ) :
    lo (c+drift true j l e) (l+jump true j e) (j+1) = lo c l j ∧
    hi (c+drift true j l e) (l+jump true j e) (j+1) = c+e := by
  simp only [lo,hi,span,jump,drift,sign_pos,pow_add]
  constructor <;> field_simp <;> ring

theorem high_edges (c l e : ℝ) (j : ℕ) :
    lo (c+drift false j l e) (l+jump false j e) (j+1) = c+e ∧
    hi (c+drift false j l e) (l+jump false j e) (j+1) = hi c l j := by
  simp only [lo,hi,span,jump,drift,sign_neg,pow_add]
  constructor <;> field_simp <;> ring

variable {b : Bool} {e c l h : ℝ} {j : ℕ}

theorem jump_tiny (b : Bool) (hj : j+1 ≤ 6) (he : |e| ≤ 1/10^22) :
    |jump b j e| ≤ 1/10^18 := by
  rw [jump,abs_mul,abs_mul,show |sign b| = 1 by cases b <;> simp [sign],one_mul,
    abs_of_pos (by positivity : (0:ℝ)<2^(j+1))]
  exact (mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj) he
    (abs_nonneg _) (by positivity)).trans (by norm_num)

theorem drift_tiny (b : Bool) (j : ℕ) (he : |e| ≤ 1/10^22) (hl : |l| ≤ 1/10^7) :
    |drift b j l e| ≤ 1/10^6 := by
  apply (abs_add_le _ _).trans
  rw [abs_neg, abs_div,abs_mul,show |sign b| = 1 by cases b <;> simp [sign],
    one_mul,abs_of_pos (by positivity : (0:ℝ)<2^(j+2)),abs_div,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hu := div_le_self (abs_nonneg l) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := j+2))
  linarith only [hu,hl,he]

theorem jump_lattice (b : Bool) (j : ℕ) (he : Aligned (width h) e) :
    Aligned (width h) (jump b j e) := by
  obtain ⟨k,hk⟩ := he
  refine ⟨(if b then 1 else -1)*2^(j+1)*k,?_⟩
  cases b <;> simp [jump,sign,hk] <;> ring

theorem halve (j : ℕ) (h : ℝ) (hj : j ≤ 7) :
    ∃ n : ℕ, width h = ((n:ℝ)*h)*2^j := by
  refine ⟨2^(7-j),?_⟩
  push_cast
  rw [mul_right_comm,←pow_add,Nat.sub_add_cancel hj,width]
  norm_num

theorem fine_lattice (hl : Aligned (width h) l) (hj : j ≤ 7) : Aligned h (l/2^j) := by
  obtain ⟨n,h₀⟩ := halve j h hj
  obtain ⟨k,rfl⟩ := hl
  rw [h₀,←mul_assoc,mul_div_cancel_right₀ _ (by positivity)]
  exact Aligned.refine (j := n) ⟨k,rfl⟩

theorem drift_lattice (b : Bool) (hj : j+1 ≤ 6) (hl : Aligned (width h) l)
    (he : Aligned (width h) e) : Aligned h (drift b j l e) := by
  have h₁ := fine_lattice hl (show j+2 ≤ 7 by omega)
  have h₂ := fine_lattice he (show 1 ≤ 7 by decide)
  rw [pow_one] at h₂
  cases b
  · rw [drift,sign_neg,neg_one_mul,neg_div,neg_neg]
    exact h₁.add h₂
  · rw [drift,sign_pos,one_mul,add_comm,←sub_eq_add_neg]
    exact h₂.sub h₁

end
end Sorting.Pooling.Fold
