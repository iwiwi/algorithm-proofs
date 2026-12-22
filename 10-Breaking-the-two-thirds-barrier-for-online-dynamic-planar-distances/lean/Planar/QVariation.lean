module
public import Planar.QCutCount

@[expose] public section

namespace Planar.QOrder
open Planar.QCircuit Planar.Credit
open scoped Classical
variable {V : Type} {n g m : Nat} {x y : V} {i j t u : Nat}

theorem total_strict {L : List V} {p q : V → Nat} (le : ∀ x ∈ L, p x ≤ q x)
    (h : x ∈ L) (lt : p x < q x) : total p L < total q L := by
  induction L with
  | nil => contradiction
  | cons y ys ih =>
    rw [total,total]
    have a := le y (List.mem_cons_self ..)
    have b : ∀ z ∈ ys, p z ≤ q z := fun _ m => le _ (List.mem_cons_of_mem _ m)
    rcases List.mem_cons.mp h with rfl|h
    · have c := total_le ys _ _ b
      omega
    · have c := ih b h
      omega

end Planar.QOrder
