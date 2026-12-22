module

public import DynamicLIS.Model

@[expose] public section

/-!
The problem specification does not use patience sorting or an LIS algorithm.
All ranks here and in the implementation are zero based.
-/
set_option autoImplicit false

namespace DynamicLIS

variable {α : Type}

theorem Exact.unique [LT α] {w : List α} {a b : Nat}
    (ha : Exact w a) (hb : Exact w b) : a = b := by
  obtain ⟨x, hx, hxi, rfl⟩ := ha.1
  obtain ⟨y, hy, hyi, rfl⟩ := hb.1
  exact Nat.le_antisymm (hb.2 _ hx hxi) (ha.2 _ hy hyi)

theorem Edit.length_le {w : List α} {n : Nat} {e : Edit α} (h : e.legal n w) :
    (e.apply w).length ≤ n := by
  cases e <;> simp [legal, apply] at * <;> omega

end DynamicLIS
