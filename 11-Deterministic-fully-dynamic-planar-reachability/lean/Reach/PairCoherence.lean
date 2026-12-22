module
public import Reach.PairRefines

@[expose] public section

/-! No additional face separation is introduced beyond the individual cuts. Pairing in any order preserves Euler equality. -/
namespace Reach.Chords
open Wagner Flux Tape
variable {X Y : Type} {a b c d x y z : X} {f g : X → X}
  {s t u : Rig X}

variable [Listed X]

theorem Ext.retains (e : Ext s t) (q : Compatible s t) (h : Fresh s t a)
    (u : Orbit (t.unpair a).face x y) (v : Orbit (cut s t a) x y)
    (m : Orbit (t.unpair a).face a (t.t a)) : Orbit t.face x y := by
  have j := t.unpair_l a
  have k := t.unpair_r a
  have d : twist (t.unpair a).face a (t.t a) = t.face := by
    rw [←on_pair j k,t.recover]
  have g := recut (t.unpair a).face_inj m (Ne.symm h.2) u
  rw [d] at g
  have p := separates s.face_inj (q.coface h) (Ne.symm h.2)
  have b : Inject (cut s t a) := twist_inj s.face_inj a (t.t a)
  rcases g with r|⟨r,w⟩|⟨r,w⟩
  · exact r
  · exact False.elim (p (((orb_rev b (e.refines q h r)).trans v).trans (e.refines q h w)))
  exact False.elim (p (((orb_rev b (e.refines q h w)).trans (orb_rev b v)).trans (e.refines q h r)))

def Agree (s t : Rig X) (x y : X) :=
  Orbit s.face x y ∧ ∀ a, Fresh s t a → Orbit (cut s t a) x y

omit [Listed X] in
theorem Agree.less (p : Agree s t x y) (a : X) : Agree s (t.unpair a) x y := by
  refine ⟨p.1,?_⟩
  intro c k
  obtain ⟨_,_,h,w⟩ := smaller_info k
  rw [cut,w]; exact p.2 c h

omit [Listed X] in
theorem Compatible.common (q : Compatible s t) (h : Fresh s t a) :
    Agree s (t.unpair a) a (t.t a) := by
  refine ⟨q.coface h,?_⟩
  intro c k
  obtain ⟨u,v,m,w⟩ := smaller_info k
  rw [cut,w]
  exact q.free m h (Ne.symm u) (Ne.symm (off u v).1)

theorem cohere {x y : X} {t : Rig X} (e : Ext s t) (q : Compatible s t)
    (p : Agree s t x y) : Orbit t.face x y := by
  by_cases u : ∃ a, Fresh s t a
  · obtain ⟨a,h⟩ := u
    exact e.retains q h (cohere (e.less h) (q.less a) (p.less a))
      (p.2 a h) (cohere (e.less h) (q.less a) (q.common h))
  rw [←e.whole u]; exact p.1
termination_by t.mass
decreasing_by all_goals have := t.unpair_mass h.2; all_goals omega

theorem step_planar (p : s.t a = a) (q : s.t b = b) (n : a ≠ b)
    (k : Orbit s.face a b) (h : s.planar) : (s.pair p q).planar := by
  rw [Rig.planar,s.attached p q (s.walk_rim k),s.pair_mass p q n,s.pair_grow p q n k]
  unfold Rig.planar at h
  omega

theorem planar {t : Rig X} (e : Ext s t) (q : Compatible s t) (p : s.planar) : t.planar := by
  by_cases u : ∃ a, Fresh s t a
  · obtain ⟨a,h⟩ := u
    have v := cohere (e.less h) (q.less a) (q.common h)
    have w := step_planar (t.unpair_l a) (t.unpair_r a) (Ne.symm h.2) v
      (planar (e.less h) (q.less a) p)
    rw [t.recover] at w
    exact w
  rw [←e.whole u]; exact p
termination_by t.mass
decreasing_by have := t.unpair_mass h.2; omega

end Reach.Chords
