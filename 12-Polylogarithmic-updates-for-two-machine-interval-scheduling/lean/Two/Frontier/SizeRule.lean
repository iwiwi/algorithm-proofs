module
public import Two.Frontier.RegisterLoad

@[expose] public section
namespace Two.Clock
open Label Machine

/-- A clock is set using just the number of jobs at the start of an
arena. Its expiry charge pays for exporting and restarting. -/
def L (m : Nat) := bits (m+1:Nat)
def height (m : Nat) := 2*L m+4
def period (m : Nat) : Int := 2^(height m+3)
def depth (m : Nat) := 4*L m+16
def H (m : Nat) := 100000000*L m
def logH (m : Nat) := 27+bits (L m)
def config (m : Nat) : Dimensions := ⟨period m,H m⟩

variable {m n : Nat}

theorem two (m : Nat) : 2≤L m := Nat.le_add_right ..
theorem pos (m : Nat) : 0<L m := Nat.le_trans (by decide) (two m)
theorem cap (m : Nat) : 6*(m+1) ≤ capacity (height m) := by
  have a := twoBound (m+1)
  have b : m+1 ≤ 2^L m := Nat.le_trans (Nat.le_succ _) (Nat.le_trans a
    (Nat.pow_le_pow_right (by decide) (by simp only [L,bits,Int.natAbs_natCast]; omega)))
  rw [capacity,show height m/2=L m+2 by unfold height; omega,Nat.pow_add]
  split <;> omega

theorem width (m : Nat) : span (height m) < period m := by
  have := twoPos (height m)
  rw [span,period,Int.pow_add]
  omega

theorem levels_le (m : Nat) : levels (period m)≤depth m := by
  rw [levels,period,← Int.pow_add]
  have := bits_pow (height m+3+(height m+3))
  unfold height depth at *
  omega

theorem large (m : Nat) : Large (H m) := Nat.le_mul_of_pos_right _ (pos m)

theorem config_ok (m : Nat) : (config m).Ok := by
  refine ⟨twoPos _,large m,?_⟩
  have := levels_le m
  have := two m
  change levels (period m)+2≤H m
  unfold depth H at *
  omega

theorem monotone (w : m≤n) : L m≤L n := bits_mono (by simp; omega)

theorem H_pow (m : Nat) : H m ≤ 2^(logH m) := by
  unfold H logH
  rw [Nat.pow_add]
  apply Nat.mul_le_mul (by decide)
  apply Nat.le_trans (Nat.le_succ _)
  apply Nat.le_trans (twoBound _)
  exact Nat.pow_le_pow_right (by decide) (by simp [bits]; omega)

end Two.Clock
