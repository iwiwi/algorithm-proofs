module
public import Reach.HubVisits

@[expose] public section

/-! After erasing the spokes, the former back darts lie on
one face of the residual component, in reverse rotation order.
The interiors of the original facial gaps lie on that face too. -/
namespace Reach.Wagner
open Flux Tape
variable {V : Type} {G : Rel V} {a b : V}

namespace Drawing
variable (d : Drawing G) {x y : d.X}

theorem r_at (t : d.p x = a) : d.p (d.s.r x) = a := (d.spot.next _).trans t

end Drawing

namespace Hub
variable (h : Hub G a b) (d : Drawing (contract G a b)) {x y w : d.X}
include h

theorem forward (m : d.p x = a) (ne : d.s.r x ≠ x) :
    internal d.s d.p a (d.s.face x) := by
  refine ⟨(d.face_label x).symm ▸ d.far m,?_⟩
  intro eq
  have t : d.s.t (d.s.face x) = x :=
    d.simple _ _ (eq.trans m.symm) (by rw [d.s.inv,d.face_label])
  have f := congrArg d.s.t t
  rw [d.s.inv] at f
  apply ne
  exact h.unique_hub d m (d.r_at m)
    ((orbit_edge _ x).step (by rw [f]; exact d.face_mate x)) |>.symm

theorem through_gap (m : d.p x = a) (p : Orbit d.s.face x w)
    (n : d.p w ≠ a) : Orbit (hide d.s d.p a).face (d.s.t x) w := by
  induction p with
  | nil => exact (n m).elim
  | @step u v r e ih =>
    by_cases k : d.p u = a
    · obtain rfl := h.unique_hub d m k r
      have q : ¬ internal d.s d.p a (d.s.t x) :=
        fun z => z.2 (by rw [d.s.inv,m])
      exact .edge ((hide_outside q).trans e)
    have j : internal d.s d.p a u :=
      ⟨k,fun f => n ((congrArg d.p e.symm).trans ((d.face_label u).trans f))⟩
    exact (ih k).step ((hide_inside j).trans e)

theorem back_edge (m : d.p x = a) :
    Orbit (hide d.s d.p a).face (d.s.t (d.s.r x)) (d.s.t x) :=
  h.through_gap d (d.r_at m)
    (orb_rev d.s.face_inj (.edge (d.face_mate x))) (d.far m)

theorem back_rim (l : d.p x = a) (r : d.p y = a) :
    Orbit (hide d.s d.p a).face (d.s.t x) (d.s.t y) := by
  have e := (d.spot x y).mpr (l.trans r.symm)
  clear r
  induction e with
  | nil => exact .nil
  | @step u v w e ih =>
    have m := ((d.spot _ _).mp w).symm.trans l
    exact ih.trans (orb_rev (hide d.s d.p a).face_inj (by rw [←e]; exact h.back_edge d m))

end Hub
end Reach.Wagner
