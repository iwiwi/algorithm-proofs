module
public import Reach.StarFace

@[expose] public section

/-! Erase all edges incident at a chosen vertex, retaining the
corners in both rotations. The new pairing is defined pointwise. -/
namespace Reach.Wagner
open Flux Tape
variable {V X : Type} {s : Rig X} {p : X → V} {a b : V}

def internal (s : Rig X) (p : X → V) (a : V) (x : X) := p x ≠ a ∧ p (s.t x) ≠ a

open Classical in
noncomputable def hide (s : Rig X) (p : X → V) (a : V) : Rig X where
  r := s.r
  perm := s.perm
  t := fun x => if internal s p a x then s.t x else x
  inv := by
    intro x
    by_cases h : internal s p a x
    · have k : internal s p a (s.t x) := ⟨h.2,by rw [s.inv]; exact h.1⟩
      simp only [ite_eq_left h,ite_eq_left k,s.inv]
    simp only [ite_eq_right h]

theorem hide_keep {x : X} (h : internal s p a x) : (hide s p a).t x = s.t x := ite_eq_left h

theorem hide_pin {x : X} (h : ¬internal s p a x) : (hide s p a).t x = x := ite_eq_right h

theorem hide_inside {x : X} (h : internal s p a x) : (hide s p a).face x = s.face x :=
  congrArg s.r (hide_keep h)

theorem hide_outside {x : X} (h : ¬internal s p a x) : (hide s p a).face x = s.r x :=
  congrArg s.r (hide_pin h)

theorem rig_same {z : Rig X} (r : s.r = z.r) (t : ∀ x, s.t x = z.t x) : s = z := by
  cases s
  cases z
  simp only [Rig.mk.injEq]
  exact ⟨r,funext t⟩

theorem hide_erase {x : X} (h : ¬internal s p a x) :
    hide (s.unpair x) p a = hide s p a := by
  refine rig_same rfl ?_
  intro y
  by_cases i : y = x
  · subst y
    rw [hide_pin h]
    simp [hide,s.unpair_l]
  by_cases j : y = s.t x
  · subst y
    have n : ¬internal s p a (s.t x) := fun m => h ⟨by
      have t := m.2; rw [s.inv] at t; exact t,m.1⟩
    rw [hide_pin n]
    simp [hide,s.unpair_r]
  have e : internal (s.unpair x) p a y ↔ internal s p a y := by
    unfold internal; rw [s.unpair_other i j]
  by_cases m : internal s p a y
  · rw [hide_keep (e.mpr m),hide_keep m,s.unpair_other i j]
  rw [hide_pin (mt e.mp m),hide_pin m]

theorem hide_planar [Listed X] (s : Rig X) (p : X → V) (a : V) (h : s.planar) :
    (hide s p a).planar := by
  by_cases q : ∃ x, s.t x ≠ x ∧ ¬internal s p a x
  · obtain ⟨x,m,n⟩ := q
    rw [← hide_erase n]
    exact hide_planar (s.unpair x) p a (s.unpair_planar m h)
  have eq : hide s p a = s := by
    refine rig_same rfl ?_
    intro x
    by_cases n : internal s p a x
    · exact hide_keep n
    rw [hide_pin n]
    exact Classical.byContradiction fun w => q ⟨_,Ne.symm w,n⟩
  rw [eq]
  exact h
termination_by s.mass
decreasing_by have := s.unpair_mass m; omega

theorem hide_cover {G : Rel V} {P : PredV V} (d : Drawing G)
    (off : ∀ v, P v → v ≠ a) : covers (hide d.s d.p a) d.p (onSet G P) := by
  intro u v e
  obtain ⟨x,t,l,r⟩ := (d.joins u v).mp e.2.2
  have i : internal d.s d.p a x := ⟨l.symm ▸ off _ e.1,r.symm ▸ off _ e.2.1⟩
  exact ⟨x,by rw [hide_keep i]; exact t,l,by rw [hide_keep i]; exact r⟩

end Reach.Wagner
