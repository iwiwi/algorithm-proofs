module
public import Reach.CutRig

@[expose] public section

/-! Restrict a labeled drawing to a connected edge subrelation.
The next surviving position is described by a first-return walk. -/
namespace Reach.Wagner
open Flux Tape
variable {V X : Type} {G H : Rel V} {p : X → V} {s : Rig X}

open Classical in
noncomputable def mask (s : Rig X) (p : X → V) {H : Rel V} (b : both H) : Rig X where
  r := s.r
  perm := s.perm
  t := fun x => if H (p x) (p (s.t x)) then s.t x else x
  inv := by
    intro x
    by_cases m : H (p x) (p (s.t x))
    · have t : H (p (s.t x)) (p (s.t (s.t x))) := by rw [s.inv]; exact b m
      simp only [ite_eq_left m,ite_eq_left t]; exact s.inv x
    simp only [ite_eq_right m]

theorem mask_on (b : both H) {x} (e : H (p x) (p (s.t x))) : (mask s p b).t x = s.t x :=
  ite_eq_left e

theorem mask_off (b : both H) {x} (e : ¬H (p x) (p (s.t x))) : (mask s p b).t x = x :=
  ite_eq_right e

theorem mask_erase (b : both H) {x} (e : ¬H (p x) (p (s.t x))) :
    mask (s.unpair x) p b = mask s p b := by
  refine rig_same rfl ?_
  intro y
  by_cases i : y = x
  · subst y
    rw [mask_off b e]
    simp [mask,s.unpair_l]
  by_cases j : y = s.t x
  · subst y
    have n : ¬H (p (s.t x)) (p (s.t (s.t x))) := by
      rw [s.inv]; exact fun l => e (b l)
    rw [mask_off b n]
    simp [mask,s.unpair_r]
  have t : H (p y) (p ((s.unpair x).t y)) ↔ H (p y) (p (s.t y)) := by
    rw [s.unpair_other i j]
  by_cases m : H (p y) (p (s.t y))
  · rw [mask_on b (t.mpr m),mask_on b m,s.unpair_other i j]
  rw [mask_off b (mt t.mp m),mask_off b m]

theorem mask_planar [Listed X] (s : Rig X) (p : X → V) (b : both H) (h : s.planar) :
    (mask s p b).planar := by
  by_cases q : ∃ x, s.t x ≠ x ∧ ¬H (p x) (p (s.t x))
  · obtain ⟨x,m,n⟩ := q
    rw [← mask_erase b n]
    exact mask_planar (s.unpair x) p b (s.unpair_planar m h)
  have eq : mask s p b = s := by
    refine rig_same rfl ?_
    intro x
    by_cases n : H (p x) (p (s.t x))
    · exact mask_on b n
    rw [mask_off b n]
    exact Classical.byContradiction fun w => q ⟨_,Ne.symm w,n⟩
  rw [eq]; exact h
termination_by s.mass
decreasing_by have := s.unpair_mass m; omega

namespace Drawing
variable (d : Drawing G) (b : both H)

def belongs (d : Drawing G) (H : Rel V) (x : d.X) := endAt H (d.p x)

theorem folds : segregated (mask d.s d.p b) (d.belongs H) := by
  intro x y t h
  induction t with
  | nil => exact h
  | @step u v _ e ih =>
    rcases e with e|e
    · change d.s.r u = v at e
      subst v; unfold belongs; rw [d.spot.next]; exact ih
    rw [←e]
    by_cases q : H (d.p u) (d.p (d.s.t u))
    · rw [mask_on b q]; exact b.at_right q
    rw [mask_off b q]; exact ih

noncomputable def sectionRig := narrow (mask d.s d.p b) (d.belongs H) (d.folds b)

theorem section_spot : locates (d.sectionRig b) (d.p ∘ Subtype.val) :=
  fun _ _ => (narrow_r _ _ _).trans (d.spot _ _)

theorem section_planar : (d.sectionRig b).planar :=
  narrow_planar (mask_planar _ _ _ d.planar) _

theorem section_live (x : Subtype (d.belongs H)) :
    (d.sectionRig b).t x ≠ x ↔ H (d.p x.val) (d.p (d.s.t x.val)) := by
  constructor
  · exact fun t => Classical.byContradiction fun e => t (Subtype.ext (mask_off b e))
  intro h eq
  have e : (mask d.s d.p b).t x.val = x.val := congrArg Subtype.val eq
  rw [mask_on b h] at e
  exact d.active _ e

theorem section_mate (x : (d.sectionRig b).Active) :
    ((d.sectionRig b).t x.val).val = d.s.t x.val.val :=
  mask_on b ((d.section_live b _).mp x.property)

theorem section_ink {x y : V} (sub : ∀ u v, H u v → G u v) (m : H x y) :
    ∃ w : (d.sectionRig b).Active, d.p w.val.val = x ∧ d.p (d.s.t w.val.val) = y := by
  obtain ⟨w,_,rfl,rfl⟩ := (d.joins x y).mp (sub _ _ m)
  exact ⟨⟨⟨w,_,m⟩,(d.section_live b _).mpr m⟩,rfl,rfl⟩

theorem section_hit (sub : ∀ u v, H u v → G u v) (x : Subtype (d.belongs H)) :
    ∃ y : (d.sectionRig b).Active, Orbit (d.sectionRig b).r x y.val := by
  obtain ⟨_,m⟩ := x.property
  obtain ⟨w,t,_⟩ := d.section_ink b sub m
  exact ⟨w,(d.section_spot b _ _).mpr t.symm⟩

end Drawing
end Reach.Wagner
