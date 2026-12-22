module
public import Reach.RigidRotation

@[expose] public section

/-! The two corners left behind by an erased nonbridge are on the same face. -/
namespace Reach.Wagner.Rig
open Flux Tape
variable {X : Type} (s : Rig X) {a b : X}

theorem leaf_mark (m : s.t a = a) (path : s.group a b) (n : b ≠ a) :
    s.r a ≠ a := by
  intro f
  apply n
  clear n
  induction path with
  | nil => rfl
  | @step x y _ e ih =>
    subst x
    exact e.elim (fun t => t.symm.trans f) (fun t => t.symm.trans m)

variable [Listed X]

theorem inside_pair (u : s.t a = a) (v : s.t b = b) (ne : a ≠ b)
    (path : s.group a b) (p : (s.pair u v).planar) : Orbit s.face a b := by
  apply Classical.byContradiction
  intro h
  have t : ¬Orbit s.face (s.r a) (s.r b) := by
    have l : Orbit s.face a (s.r a) := .edge (congrArg s.r u)
    have r : Orbit s.face b (s.r b) := .edge (congrArg s.r v)
    exact fun z => h ((l.trans z).trans (orb_rev s.face_inj r))
  have e := s.euler_le
  rw [planar,s.attached u v path,s.pair_mass u v ne] at p
  rw [score,s.pair_face,show (s.pair u v).r = s.r from rfl] at p
  rw [score] at e
  have c := join_count (f:=s.face) s.face_inj t
  omega

theorem erased (ne : s.t a ≠ a) (path : (s.unpair a).group a (s.t a))
    (p : s.planar) : Orbit (s.unpair a).face a (s.t a) := by
  apply (s.unpair a).inside_pair (s.unpair_l a) (s.unpair_r a) ne.symm path
  rwa [s.recover]

end Reach.Wagner.Rig
