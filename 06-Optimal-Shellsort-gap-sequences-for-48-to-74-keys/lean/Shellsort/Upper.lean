module

public import Shellsort.Walk

/-! Apply the checked dynamic program after the fixed-cost leading gaps. -/

@[expose] public section
namespace Shellsort

open Rank Grid

theorem first_upper {F : Book} (hf : Certificate F) {x : List Nat} (hx : Input 48 x) :
    cost x [26,9,7,4,1] ≤ 418 := by
  have h := Path.last_four hf (after hx (by decide : 0 < 26)) (pass26 hx)
  change (pass x 26).2 + cost (pass x 26).1 [9,7,4,1] ≤ 418
  rw [short_cost hx (.inl rfl)]
  exact h.1

theorem second_upper {F : Book} (hf : Certificate F) {x : List Nat} (hx : Input 48 x) :
    cost x [47,26,9,7,4,1] ≤ 418 := by
  let y := (pass x 47).1
  have hy : Input 48 y := after hx (by decide)
  have h := Path.last_four hf (after hy (by decide : 0 < 26)) (pass26 hy)
  have ht := h.2 (keep_endpoints hy (pass47 hx))
  change (pass x 47).2 + ((pass y 26).2 + cost (pass y 26).1 [9,7,4,1]) ≤ 418
  rw [short_cost hx (.inr rfl), short_cost hy (.inl rfl)]
  omega

end Shellsort
