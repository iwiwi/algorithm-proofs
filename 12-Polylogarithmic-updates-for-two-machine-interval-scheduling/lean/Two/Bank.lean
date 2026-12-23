module

public import Two.Adapt

@[expose] public section

namespace Two

theorem charge_mem {α : Type} {l : List α} {x : α} (h : x ∈ l) (f : α → Nat) :
    f x ≤ charge l f := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [charge_cons]
    rcases List.mem_cons.mp h with rfl|u
    · omega
    · have := ih u; omega

theorem ranks_bound {α : Type} {l : List α} (r : α → Nat)
    (a : l.Pairwise (fun x y => r x < r y)) {hi lo : Nat}
    (b : ∀ x ∈ l, lo ≤ r x ∧ r x < hi) : l.length ≤ hi-lo := by
  induction l generalizing lo with
  | nil => exact Nat.zero_le _
  | cons x l ih =>
    obtain ⟨c,d⟩ := List.pairwise_cons.mp a
    have z := b x (.head _)
    have k := ih d (lo:=r x+1) (fun y m => ⟨c y m,(b y (.tail _ m)).2⟩)
    simp; omega

end Two
