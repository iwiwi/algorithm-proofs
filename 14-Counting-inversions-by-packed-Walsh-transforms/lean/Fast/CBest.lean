module

public import Fast.CRecurrence
public import Fast.Recurrence

@[expose] public section
namespace Fast.Cascade
open Mat

/-- The fixed circuit search can use either guarantee. -/
def best (z : ℕ) := min (Scale.cost z) (cost z)

theorem best_rate {F : Type} [Field F] [Fintype F] {n z : ℕ}
    (hn : n ≤ 2^(2*z)) (hf : Large F n) : Rate (walsh F (Fin n)) (best z) := by
  unfold best
  rcases le_total (Scale.cost z) (cost z) with h|h
  · rw [min_eq_left h]
    exact Scale.closed hn hf
  rw [min_eq_right h]
  exact closed hn hf

end Fast.Cascade
