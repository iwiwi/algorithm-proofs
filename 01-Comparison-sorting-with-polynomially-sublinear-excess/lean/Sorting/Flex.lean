module

public import Sorting.Rescale
public import Sorting.Supplied

@[expose] public section
set_option exponentiation.threshold 5000

/-!
# The common rate used in both regimes

The small-b construction will be transferred to this power law.
For larger b the two direct tournaments will suffice.
-/

namespace Sorting.Flex
noncomputable section

def theta : ℝ := 15/10^36
def params : Params where
  rate := 1/1000
  gain := Stock.gain
  p := 2*10^8
  minLength := 1000
  rate_pos := by norm_num
  rate_lt := by norm_num
  gain_pos := Stock.gain_p
  length_pos := by norm_num

theorem tp : 0 < theta := by unfold theta;positivity
theorem ts : theta ≤ 1/24 := by norm_num [theta]
theorem tiny : theta*Tourney.H ≤ 1 := by norm_num [theta,Tourney.H]

theorem ok : Admissible params theta :=
  ⟨by change 2^24 ≤ 2*(10:ℕ)^8;decide,tp,by
    change (2:ℝ)^65*theta ≤ 1/1000
    norm_num [theta],le_rfl,le_rfl⟩

end
end Sorting.Flex
