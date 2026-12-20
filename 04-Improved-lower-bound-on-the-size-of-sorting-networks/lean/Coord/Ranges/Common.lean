module

public import Coord.Polygon

/-! Split the upper triangular kernel calculation into small contiguous ranges. -/
@[expose] public section
namespace Polygon

def Checked (u v : Nat) : Prop :=
  ∀ i : Nat, u ≤ i → i < v → ∃ lo hi, lo ≤ i ∧ i < hi ∧ checkPoolSlice lo hi = true

theorem Checked.of_test {u v : Nat} (h : checkPoolSlice u v = true) : Checked u v :=
  fun _ h1 h2 => ⟨u, v, h1, h2, h⟩

theorem Checked.join {u v w : Nat} (l : Checked u v) (r : Checked v w) : Checked u w := by
  intro i hu hw
  by_cases h : i < v
  · exact l _ hu h
  · exact r _ (Nat.le_of_not_lt h) hw

end Polygon
