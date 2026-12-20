module

public import Shellsort.Cover
public import Shellsort.Witnesses

/-! Exclusion of every non-optimal reduced table at length 48. -/
@[expose] public section
namespace Shellsort

/-- All tables except the two with consecutive codes have a cost above 418.
The evidence for the other tables is checked by reduction in the kernel. -/
theorem exclude48 (hs : List Nat) (hr : Reduced 48 hs) :
    (hs = [26,9,7,4,1] ∨ hs = [47,26,9,7,4,1]) ∨
    ∃ xs, Input 48 xs ∧ 419 ≤ cost xs hs := by
  obtain ⟨m,hm,rfl⟩ := Codes.covers hr
  by_cases h : m < 10170484654080
  · exact .inr (Blocks.first _ hm (Nat.zero_le _) h)
  by_cases t : 10170484654082 ≤ m
  · exact .inr (Blocks.last _ hm t hm)
  have pair : m = 10170484654080 ∨ m = 10170484654081 := by omega
  rcases pair with rfl | rfl
  · exact .inl (.inl (by decide +kernel))
  · exact .inl (.inr (by decide +kernel))

/-- The worst cost at every reduced table is at least 418. -/
theorem lower48 (hs : List Nat) (hr : Reduced 48 hs) :
    ∃ xs, Input 48 xs ∧ 418 ≤ cost xs hs := by
  rcases exclude48 hs hr with ((rfl|rfl)|⟨xs,hx,h⟩)
  · exact ⟨input1,attains1.1,Nat.le_of_eq attains1.2.symm⟩
  · exact ⟨input2,attains2.1,Nat.le_of_eq attains2.2.symm⟩
  · exact ⟨xs,hx,by omega⟩

theorem necessary48 (hs : List Nat) (hr : Reduced 48 hs)
    (h : ∀ xs, Input 48 xs → cost xs hs ≤ 418) :
    hs = [26,9,7,4,1] ∨ hs = [47,26,9,7,4,1] := by
  rcases exclude48 hs hr with ok|⟨xs,hx,ht⟩
  · exact ok
  · have := h xs hx
    omega

end Shellsort
