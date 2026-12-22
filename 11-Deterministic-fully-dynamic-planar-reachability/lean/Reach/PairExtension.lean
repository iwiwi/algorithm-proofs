module
public import Reach.PairTwist

@[expose] public section

/-! Inclusion of pairings on one fixed collection of stars. All darts left by deletion remain as marked corners. -/
namespace Reach.Chords
open Wagner Flux Tape
variable {X Y : Type} {a b c d x y z : X} {f g : X → X}
  {s t u : Rig X}

structure Ext (s t : Rig X) : Prop where
  same : s.r = t.r
  keep : ∀ {x}, s.t x ≠ x → t.t x = s.t x

def Fresh (s t : Rig X) (x : X) := s.t x = x ∧ t.t x ≠ x

theorem Ext.flip (e : Ext s t) (h : Fresh s t x) : Fresh s t (t.t x) := by
  refine ⟨?_,fun k => h.2 (t.mate k)⟩
  by_cases q : s.t (t.t x) = t.t x
  · exact q
  have m := e.keep q
  have z : s.t (t.t x) = s.t x := m.symm.trans ((t.inv _).trans h.1.symm)
  exact False.elim (h.2 (s.mate z))

theorem Ext.same_at (e : Ext s t) (h : ¬Fresh s t x) : t.t x = s.t x := by
  by_cases q : s.t x = x
  · exact (Classical.byContradiction (fun v => h ⟨q,v⟩) : t.t x = x).trans q.symm
  exact e.keep q

theorem Ext.whole (e : Ext s t) (h : ¬∃ x, Fresh s t x) : s=t :=
  rig_same e.same (fun x => (e.same_at (fun k => h ⟨x,k⟩)).symm)

theorem Ext.trans (e : Ext s t) (d : Ext t u) : Ext s u :=
  ⟨e.same.trans d.same,fun h => (d.keep (by rw [e.keep h]; exact h)).trans (e.keep h)⟩

theorem Ext.less (e : Ext s t) (h : Fresh s t a) : Ext s (t.unpair a) := by
  refine ⟨e.same,?_⟩
  intro x w
  rw [t.unpair_other (a:=a) (x:=x) (fun v => w (v.symm ▸ h.1)) (fun v => w (v.symm ▸ (e.flip h).1)),e.keep w]

theorem unpaired (t : Rig X) (a : X) : Ext (t.unpair a) t := by
  refine ⟨rfl,?_⟩
  intro x w
  exact (t.unpair_other (a:=a) (x:=x) (fun v => w (v.symm ▸ t.unpair_l a))
    (fun v => w (v.symm ▸ t.unpair_r a))).symm

theorem paired (p : s.t a = a) (q : s.t b = b) : Ext s (s.pair p q) :=
  ⟨rfl,fun w => s.pair_else p q (fun v => w (v.symm ▸ p)) (fun v => w (v.symm ▸ q))⟩

noncomputable def Ext.extra (e : Ext s t) (h : Fresh s t a) :=
  s.pair h.1 (e.flip h).1

theorem Ext.add (e : Ext s t) (h : Fresh s t a) : Ext (e.extra h) t := by
  refine ⟨e.same,?_⟩
  intro x w
  unfold extra at *
  by_cases m : x=a
  · rw [m,s.pair_a]
  by_cases n : x=t.t a
  · rw [n,s.pair_b,t.inv]
  rw [s.pair_else _ _ m n] at w ⊢
  exact e.keep w

theorem Ext.group (e : Ext s t) (g : s.group x y) : t.group x y := by
  apply g.expand
  rintro x y (u|u)
  · rw [e.same] at u; exact .edge (.inl u)
  by_cases p : s.t x = x
  · rw [←u,p]; exact .nil
  exact .edge (.inr ((e.keep p).trans u))

variable [Listed X]

theorem down {t : Rig X} (e : Ext s t) (h : t.planar) : s.planar := by
  by_cases q : ∃ a, Fresh s t a
  · obtain ⟨a,k⟩ := q
    exact down (e.less k) (t.unpair_planar k.2 h)
  rw [e.whole q]; exact h
termination_by t.mass
decreasing_by have := t.unpair_mass k.2; omega

end Reach.Chords
