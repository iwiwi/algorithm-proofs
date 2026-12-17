module

public import Sorting.Diffuse

@[expose] public section

/-!
# Resolution by rank in the new tournament
-/

namespace Sorting.Crown
open Tourney
open Finset

noncomputable section

def bits : ℕ → ℕ
  | 0 => 1
  | j+1 => 68 + 4*(j+1)

def bins (j : ℕ) : ℕ := 2^bits j
def inflation (j d : ℕ) : ℝ := 4*(bins j : ℝ)*25^d

theorem bins_pos (j : ℕ) : 0 < bins j := Nat.two_pow_pos _
theorem bins_rpos (j : ℕ) : 0 < (bins j:ℝ) := Nat.cast_pos.mpr (bins_pos j)
theorem bins_one (j : ℕ) : 1 ≤ (bins j : ℝ) := by exact_mod_cast bins_pos j
theorem bins_cast (j : ℕ) : (bins j:ℝ) = 2^bits j := by simp [bins]
theorem bits_le (j : ℕ) : (bits j:ℝ) ≤ 68 + 4*(j:ℝ) := by
  cases j <;> simp only [bits] <;> push_cast <;> norm_num
theorem inf_pos (j d : ℕ) : 0 < inflation j d :=
  mul_pos (mul_pos (by norm_num) (bins_rpos _)) (by positivity)
theorem inf_large (j d : ℕ) : 25^d ≤ inflation j d :=
  le_mul_of_one_le_left (by positivity) (by linarith only [bins_one j])

end
end Sorting.Crown