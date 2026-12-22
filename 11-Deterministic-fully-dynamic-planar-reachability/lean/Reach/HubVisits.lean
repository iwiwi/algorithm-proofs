module
public import Reach.HideHub

@[expose] public section

/-! Face occurrences at the hub and at the residual vertices. -/
namespace Reach.Wagner
open Flux Tape

namespace Drawing
variable {V : Type} {G : Rel V} (d : Drawing G) {a : V} {x : d.X}

theorem planar : d.s.planar := by
  obtain ⟨x⟩ := d.dart
  exact d.s.flat_planar d.flat d.connected x

theorem face_label (x : d.X) : d.p (d.s.face x) = d.p (d.s.t x) :=
  d.spot.next _

theorem face_mate (x : d.X) : d.s.face (d.s.t x) = d.s.r x := by
  simp only [Rig.face,Function.comp_apply,d.s.inv]

theorem far (m : d.p x = a) : d.p (d.s.t x) ≠ a :=
  fun e => d.different x (m.trans e.symm)

theorem covers_on (P : PredV V) : covers d.s d.p (onSet G P) :=
  fun _ _ h => (d.joins _ _).mp h.2.2

end Drawing

namespace Hub
variable {V : Type} {G : Rel V} {a b : V} (h : Hub G a b)
variable (d : Drawing (contract G a b)) {x y : d.X}
include h

theorem neighbor (m : d.p x = a) : rest G a b (d.p (d.s.t x)) :=
  h.aside (d.present _) (d.far m)

theorem unique_hub (m : d.p x = a) (n : d.p y = a) (w : Orbit d.s.face x y) :
    x = y := by
  refine simple_visit d.planar d.spot (m.trans n.symm) w ?_ (d.covers_on (rest G a b))
    (h.neighbor d m) (h.passes (h.neighbor d m) (h.neighbor d n))
  exact fun _ z t => z.2 (.inl (t.trans m))

omit h in
theorem remains (u : internal d.s d.p a x) :
    G (d.p x) (d.p (d.s.t x)) :=
  same_edge u.1 u.2 (d.edge x)

theorem inner_end (u : internal d.s d.p a x) :
    leftOver G (three a b (d.p x)) (d.p (d.s.t x)) := by
  obtain ⟨l,m⟩ := h.live (d.present (d.s.t x))
  refine ⟨l,?_⟩
  rintro (e|e|e)
  · exact u.2 e
  · exact m e
  exact d.different x e.symm

theorem unique_rest (m : internal d.s d.p a x) (n : internal d.s d.p a y) (e : d.p x = d.p y)
    (w : Orbit (hide d.s d.p a).face x y) : x = y := by
  let P := leftOver G (three a b (d.p x))
  have c := hide_cover d (a:=a) (P:=P) (fun v t f => t.2 (.inl f))
  have l : P (d.p (d.s.t x)) := h.inner_end d m
  have r : P (d.p (d.s.t y)) := by
    unfold P
    rw [e]
    exact h.inner_end d n
  have u : Within (contract G a b) P (d.p (d.s.t x)) (d.p (d.s.t y)) :=
    (h.choose.2 _ _ _ l r).expand fun _ _ t =>
      .edge ⟨t.1,t.2.1,h.survives t.2.2 (fun q => t.1.2 (.inr (.inl q)))
        (fun q => t.2.1.2 (.inr (.inl q)))⟩
  refine simple_visit (hide_planar _ _ _ d.planar) d.spot e w
    (fun _ t f => t.2 (.inr (.inr f))) c ?_ ?_
  · rw [hide_keep m]
    exact l
  rw [hide_keep m,hide_keep n]
  exact u

end Hub
end Reach.Wagner
