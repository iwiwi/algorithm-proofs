module

public import Sorting.DirectSupply
public import Sorting.Accelerate

@[expose] public section
set_option exponentiation.threshold 5000

/-!
# One power law for the entire round
-/

namespace Sorting.Steady
noncomputable section

def degree : ℕ := 2*10^8
def boost : ℕ := 10^28
def params : Params := { Flex.params with p := degree }

theorem ok : Admissible params Flex.theta := ⟨by decide,Flex.tp,Flex.ok.tiny,le_rfl,le_rfl⟩

theorem floor (B : ℝ) (hb : 0 < B) (hc : B ≤ 1) :
    2 ≤ Flex.theta*B*(1/(params.rate*B)^params.p)^(Flex.theta*boost) := by
  have hp : (params.p:ℝ)*(Flex.theta*boost) = (↑(30:ℕ):ℝ) := by
    change (degree:ℝ)*(Flex.theta*boost) = _
    norm_num [degree,Flex.theta,boost]
  have h₂ : 2*params.rate^30 ≤ Flex.theta := by
    change 2*(1/(1000:ℝ))^30 ≤ Flex.theta
    norm_num [Flex.theta]
  have hrp := params.rate_pos
  rw [← one_div_pow,← Real.rpow_natCast_mul (by positivity),hp,Real.rpow_natCast,
    one_div_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_pow]
  have he : B^30 ≤ B := pow_le_of_le_one hb.le hc (by decide)
  linarith only [mul_le_mul_of_nonneg_right h₂ hb.le,
    mul_le_mul_of_nonneg_left he (pow_nonneg hrp.le 30)]

theorem round : ContinuousRound params Flex.theta := by
  have he : Supplied params Flex.theta := Direct.supplies (p := degree) (by decide)
  exact (he.accelerate ok (q := boost) (by decide) (by norm_num [Flex.theta,boost])
    (by norm_num [Flex.theta,boost,Tourney.H]) floor).round ok

end
end Sorting.Steady
