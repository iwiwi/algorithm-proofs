module
public import Reach.LogWork

@[expose] public section

/-! No supplied width, separator, size bound or hierarchy. A
single archive serves all query pairs with the indicated exponents.
The charged table operations are defined in Serve, Descend and LoadArcs.
The input to this theorem is a map, not a sequence of abstract arc edits. -/
namespace Reach.Thirds
open Flux Tape Contours Cost Model Tape.Archive
variable {V F E : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
    {p : Ends V E} {d : Ends F E} {L : List E}
    {U : List V} {D : List F} {r : Dart E → Dart E}

theorem bound_down {n a b c d x y : Nat} (h : bound n a b c d x) (le : y ≤ x) :
    bound n a b c d y := Nat.le_trans (Nat.pow_le_pow_left le b) h

def Indexed (p : Ends V E) (d : Ends F E) (r : Dart E → Dart E)
    (U : List V) (L : List E) (dir : Signal (Dart E)) : Prop :=
  ∃ (W : Nat) (R : Panel (Pins p U L) (side d) (rot r) (rails L))
    (h : Archive (atEdge (Pins p U L) (enable dir)) (range U L) W R),
    W ≤ 13*radius U.length ∧ h.height ≤ 6*U.length.log2 ∧
    h.nodes + 1 = 2*U.length ∧ bound U.length 1 1 5042100 3 h.payload ∧
    ∀ x y,
      let s := source (Pins p U L) (enable dir)
      bound U.length 1 2 2400000000 4 (h.service s (Ref U L x) (Ref U L y)) ∧
      (h.evaluate s (Ref U L x) (Ref U L y) = true ↔ Path (graphOf p dir) x y)

/-- Static theorem, valid in particular at every new phase. -/
theorem index (s : Sphere p d L U D) (o : Orders p d r) (ne : simpleEnds p)
    (all : ∀ e, e ∈ L) (sub : Cubic p L) (dir : Signal (Dart E)) : Indexed p d r U L dir := by
  obtain ⟨H,high,result⟩ := instantiate s o ne all sub (radius_pos U.length)
  obtain ⟨R,h,eq,nodes,storage,solve⟩ := result dir
  obtain ⟨edges,faces⟩ := counts s sub
  have cap := thin faces
  exact ⟨_,R,h,cap,Nat.le_trans (Nat.le_of_eq eq) high,nodes,
    bound_down (space_linear high cap edges) storage,fun x y =>
      ⟨bound_down (service_root high cap) (solve x y).1,(solve x y).2⟩⟩

end Reach.Thirds
