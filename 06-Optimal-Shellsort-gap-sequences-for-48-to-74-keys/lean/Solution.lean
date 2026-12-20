module

public import Shellsort.Lower
public import Shellsort.Upper
public import Shellsort.Data

@[expose] public section

namespace Shellsort

/-- At length 48 every reduced table needs at least 418 comparisons on
some permutation. The tables with worst cost at most 418 are exactly
the two displayed, both valid. Thus 418 is the minimum worst cost. -/
theorem optimal48 :
    Reduced 48 [26,9,7,4,1] ∧ Reduced 48 [47,26,9,7,4,1] ∧
    ∀ hs, Reduced 48 hs →
      (∃ xs, Input 48 xs ∧ 418 ≤ cost xs hs) ∧
      ((∀ xs, Input 48 xs → cost xs hs ≤ 418) ↔
        hs = [26,9,7,4,1] ∨ hs = [47,26,9,7,4,1]) := by
  refine ⟨by simp [Reduced],by simp [Reduced],?_⟩
  intro hs hr
  refine ⟨lower48 hs hr, necessary48 hs hr, ?_⟩
  rintro (rfl | rfl) xs hx
  · exact first_upper Data.data_ok hx
  · exact second_upper Data.data_ok hx

end Shellsort

