module
public import Reach.DartBackbone

@[expose] public section

/-! Four ancestor paths per dart. Both ends of a broken face step are anchored around that entire face. -/
namespace Reach.Paths
open Wagner _root_.Reach.Sep Flux Tape
variable {V X E : Type} {G T : Rel V} {r : V} {d : V → Nat} {x y z : X}

variable (c : Drawing G)

def side (c : Drawing G) (T : Rel V) (a : V) (i : c.X) :=
  Path T a (c.p i) ∨ Path T a (c.p (c.s.t i))

def cover (c : Drawing G) (T : Rel V) (a : V) (i : c.X) :=
  side c T a i ∨ side c T a (pick (Orbit c.s.face) i)

def walk (c : Drawing G) (T : Rel V) (a : V) := within (full (lace c T)) (cover c T a)

variable {c} {a : V} {i j : c.X}

theorem side.flip (t : side c T a i) : side c T a (c.s.t i) := by
  unfold side
  rw [c.s.inv]
  exact t.symm

theorem walk.rev (e : walk c T a i j) : walk c T a j i :=
  ⟨e.2.1,e.1,wire.swap e.2.2⟩

theorem retrace (p : Path (walk c T a) i j) : Path (walk c T a) j i :=
  back (fun _ _ e => walk.rev e) p

theorem follow_face (p : Orbit c.s.face i j)
    (b : side c T a (pick (Orbit c.s.face) i)) : Path (walk c T a) i j := by
  have k (z) (h : Orbit c.s.face i z) : cover c T a z :=
    .inr ((pick_congr.mpr ((orb_eq c.s.face_inj).mpr h)) ▸ b)
  apply open_ring c.s.face_inj p (fun _ _ e => walk.rev e)
  intro z h q
  exact ⟨k _ h,k _ (h.trans (orbit_edge _ _)),.inl ⟨z,q⟩,trivial,.inl rfl⟩

theorem one_face (b : side c T a i) (w : cover c T a (c.s.face i)) :
    Path (walk c T a) i (c.s.face i) := by
  by_cases h : marked (pick (Orbit c.s.face)) i
  · exact follow_face (orbit_edge _ _) (h.symm ▸ b)
  exact .edge ⟨.inl b,w,.inl ⟨i,h⟩,trivial,.inl rfl⟩

theorem spin_corner (h : Path T a (c.p i)) :
    Path (walk c T a) (c.s.t i) (c.s.r i) := by
  have b : side c T a i := .inl h
  rw [←c.face_mate]
  exact one_face b.flip (.inl (.inl (by rw [c.face_mate,c.spot.next]; exact h)))

theorem cross_corner (h : Path T a (c.p (c.s.t i))) :
    Path (walk c T a) i (c.s.r (c.s.t i)) :=
  one_face (.inr h) (.inl (.inl (by rw [c.face_label]; exact h)))

theorem free_turn (h : Path T a (c.p i)) (f : ¬onTree c T i) :
    Path (walk c T a) i (c.s.r i) := by
  have b : side c T a i := .inl h
  refine Path.trans (Path.edge ⟨.inl b,.inl b.flip,?_⟩) (spin_corner h)
  by_cases k : freeSide c T (c.s.t i)
  · exact ⟨.inr ⟨_,k⟩,trivial,.inr (Prod.ext rfl (c.s.inv _))⟩
  exact ⟨.inr ⟨_,(free_either c i f).mpr k⟩,trivial,.inl rfl⟩

end Reach.Paths
