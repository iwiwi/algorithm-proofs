module
public import Reach.RotationSystem

@[expose] public section

/-! The all-edges physical face permutation is a vertex order
system for the dual. This includes repeated visits to a bridge. -/

namespace Reach.Tape
open Flux
variable {V E F : Type} {p : Ends V E} {d : Ends F E} {r : Dart E → Dart E}
    {L : List E} {U : List V} {W : List F}
    {x y : Dart E} {w : List (Dart E)}


variable [DecidableEq V] [DecidableEq E] [DecidableEq F]

theorem Orders.adjoint (o : Orders p d r) (pl : Plane p d L)
    (all : ∀ e, e ∈ L) (a : Full p L) : Orders d p (spin r ones) := by
  have cl : Collapse d L ones id := by
    refine ⟨fun e _ h => ?_,?_⟩
    · contradiction
    rintro x y h
    change x = y at h
    subst y; exact .nil
  have filter : L.filter ones = L := List.filter_eq_self.mpr (fun _ _ => rfl)
  refine ⟨spin_inj o _,?_,?_,?_⟩
  · intro x
    change site d (r (twin x)) = site d x
    rw [o.face,twin_twin]
  · intro x
    exact o.tail (twin x)
  · intro x y eq
    exact around_face o cl all pl.distinct (by rw [filter]; exact pl)
      (by rw [filter]; exact a _ _) eq

theorem Orders.sphere (o : Orders p d r) (u : Universe U) (f : Universe W)
    (nd : L.Nodup) (all : ∀ e, e ∈ L) (a : Full p L) (b : Full d L)
    (size : U.length + W.length = L.length + 2) : Sphere p d L U W := by
  have pl := o.planar u f nd all a b size
  obtain ⟨z,_⟩ := u.root
  exact ⟨u,f,nd,a,b,pl.rotation,(o.adjoint pl all a).tours nd all ⟨z⟩,size⟩

end Reach.Tape
