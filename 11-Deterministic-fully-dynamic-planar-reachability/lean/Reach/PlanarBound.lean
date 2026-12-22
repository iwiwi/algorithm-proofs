module
public import Reach.PlanarLift

@[expose] public section

/-! The cycle-rank obstruction for the selected minor. It uses only the incidence integrals of the original sphere, without assuming that a minor of a sphere map is planar. -/
namespace Reach.Planarity
open Flux
variable {V F E I : Type} {p : Ends V E} {d : Ends F E} {q : Ends I E}
  {L A B C : List E} {U : List V} {W : List F} {X : List I}
  {e a b : E} {x y : V} {i j : I} {r : Nat}

variable [DecidableEq I] [DecidableEq E] [DecidableEq V] [DecidableEq F]
  {f : V → I} {M : I → PredV V}
theorem Blocks.estimate (h : Blocks p L A f M) (t : Sphere p d L U W)
    (v : Universe X) (g : Girth (relabel p f) A r) (m : X.length ≤ A.length) :
    r * (A.length + 2 - X.length) ≤ 2*A.length := by
  obtain ⟨a,c⟩ := collapse d L (keep p f A)
  have w := t.plane.erase c t.vertices t.faces
  have closed := h.closed w
  obtain ⟨T,k,u,s⟩ := any_forest (relabel p f) A v
  obtain ⟨C,z⟩ := take_labels (nodup k) u
  obtain ⟨D,o,l⟩ := h.cotree w z s t.faces
  have nx := forest_limit k v
  have nz := z.length_eq
  rw [List.length_append] at nz
  have dn := l.length_eq
  have sub : D ⊆ A := fun _ h => z.symm.subset (List.mem_append_right _ (l.subset h))
  have ne : D ≠ [] := by intro e; rw [e,List.length_nil] at dn; omega
  exact Nat.le_trans (Nat.mul_le_mul_left r (by omega : A.length + 2 - X.length ≤ D.length+1))
    (count (closed.girth g h.unique) o ne sub)

end Reach.Planarity
