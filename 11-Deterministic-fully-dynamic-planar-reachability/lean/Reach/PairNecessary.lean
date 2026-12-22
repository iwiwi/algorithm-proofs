module
public import Reach.PairExtension

@[expose] public section

/-! Planarity forces compatibility. If an additional edge has both ends in one component, it must be inserted into a single face. -/
namespace Reach.Chords
open Wagner Flux Tape
variable {X Y : Type} {a b c d x y z : X} {f g : X → X}
  {s t u : Rig X}

noncomputable def cut (s t : Rig X) (a : X) := twist s.face a (t.t a)

structure Compatible (s t : Rig X) : Prop where
  coface : ∀ {a}, Fresh s t a → Orbit s.face a (t.t a)
  free : ∀ {a c}, Fresh s t a → Fresh s t c → c ≠ a → c ≠ t.t a →
    Orbit (cut s t a) c (t.t c)

theorem Ext.cut_face (e : Ext s t) (h : Fresh s t a) :
    (e.extra h).face = cut s t a := on_pair ..

variable [Listed X]

theorem must_share (p : s.t a = a) (q : s.t b = b) (n : a≠b)
    (k : s.group a b) (d : (s.pair p q).planar) : Orbit s.face a b := by
  apply Classical.byContradiction
  intro h
  have u : ¬Orbit s.face (s.r a) (s.r b) := by
    have w : ¬Orbit s.face (s.face a) (s.face b) := mt (same_next s.face_inj).mp h
    simpa only [Rig.face,Function.comp_apply,p,q] using w
  have r : cycles (turn s.face (s.r a) (s.r b)) + 1 = cycles s.face := join_count (f:=s.face) s.face_inj u
  have v := s.euler_le
  rw [Rig.planar,s.attached p q k,s.pair_mass p q n,Rig.score,s.pair_face,
    show (s.pair p q).r=s.r from rfl] at d
  rw [Rig.score] at v
  omega

theorem Ext.share (e : Ext s t) (d : t.planar) (h : Fresh s t a)
    (w : s.group a (t.t a)) : Orbit s.face a (t.t a) :=
  must_share h.1 (e.flip h).1 (Ne.symm h.2) w (down (e.add h) d)

theorem Ext.necessary (e : Ext s t) (d : t.planar)
    (w : ∀ {a}, Fresh s t a → s.group a (t.t a)) : Compatible s t := by
  refine ⟨fun h => e.share d h (w h),?_⟩
  intro a c h k p q
  have v : Fresh (e.extra h) t c := by
    refine ⟨?_,k.2⟩
    rw [Ext.extra,s.pair_else _ _ p q,k.1]
  rw [←e.cut_face h]
  exact (e.add h).share d v ((paired h.1 (e.flip h).1).group (w k))

end Reach.Chords
