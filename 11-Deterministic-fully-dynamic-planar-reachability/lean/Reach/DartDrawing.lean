module
public import Reach.StripPins

@[expose] public section

/-! Labeled maps. The auxiliary maps may carry marked corners and
parallel edges. A drawing is the reduced representative. -/
namespace Reach.Wagner
open Flux Tape
variable {X V Y : Type}

def ink (s : Rig X) (p : X → V) (u v : V) :=
  ∃ x, s.t x ≠ x ∧ p x = u ∧ p (s.t x) = v

def locates (s : Rig X) (p : X → V) := ∀ x y, Orbit s.r x y ↔ p x = p y

def exactDarts (s : Rig X) (p : X → V) :=
  ∀ x y, p x = p y → p (s.t x) = p (s.t y) → x = y

def endAt (G : Rel V) (u : V) := ∃ v, G u v

def linked (G : Rel V) := ∀ x y, endAt G x → endAt G y → Path G x y

structure Drawing (G : Rel V) : Type 1 where
  X : Type
  [finite : Listed X]
  dart : Nonempty X
  s : Rig X
  p : X → V
  spot : locates s p
  joins : ∀ u v, G u v ↔ ink s p u v
  different : ∀ x, p x ≠ p (s.t x)
  simple : exactDarts s p
  connected : s.solid
  flat : s.flat

attribute [instance] Drawing.finite

variable {s : Rig X} {p : X → V} {G : Rel V}

theorem locates.next (h : locates s p) (x : X) : p (s.r x) = p x :=
  ((h _ _).mp (orbit_edge s.r x)).symm

theorem ink_step (v : s.t x ≠ x) (p : X → V) : ink s p (p x) (p (s.t x)) :=
  ⟨x,v,rfl,rfl⟩

theorem ink_rev {x y : V} (m : ink s p x y) : ink s p y x := by
  obtain ⟨w,h,rfl,rfl⟩ := m
  exact ⟨s.t w,(fun e => h (s.mate e)),rfl,congrArg p (s.inv w)⟩

theorem linked_walk (h : locates s p) (sub : ∀ u v, G u v → ink s p u v)
    {x y : X} (r : Path G (p x) (p y)) : s.group x y := by
  suffices ∀ v, Path G (p x) v → ∀ z, p z = v → s.group x z from this _ r _ rfl
  intro v t
  induction t with
  | nil =>
    intro z e
    exact s.walk_star ((h _ _).mpr e.symm)
  | @step u v _ e ih =>
    intro z f
    obtain ⟨w,_,g,a⟩ := sub u v e
    exact ((ih w g).trans (s.walk_t w)).trans (s.walk_star ((h _ _).mpr (a.trans f.symm)))

theorem linked_solid (h : locates s p) (sub : ∀ u v, G u v → ink s p u v)
    (live : ∀ x, endAt G (p x)) (u : linked G) : s.solid :=
  fun x y => linked_walk h sub (u _ _ (live x) (live y))

namespace Drawing
variable (d : Drawing G)

theorem active (x : d.X) : d.s.t x ≠ x :=
  fun e => d.different x (congrArg d.p e.symm)

theorem edge (x : d.X) : G (d.p x) (d.p (d.s.t x)) :=
  (d.joins _ _).mpr (ink_step (d.active x) _)

theorem present (x : d.X) : endAt G (d.p x) := ⟨_,d.edge x⟩

theorem at_iff (u : V) : endAt G u ↔ ran d.p u := by
  constructor
  · rintro ⟨v,h⟩
    obtain ⟨x,_,e,_⟩ := (d.joins _ _).mp h
    exact ⟨_,e⟩
  rintro ⟨x,rfl⟩
  exact d.present x

theorem exact_euler : 2*(cycles d.s.r + cycles d.s.face) = pop d.X + 4 := by
  obtain ⟨x⟩ := d.dart
  have e : d.s.mass = pop d.X := by
    rw [Rig.mass,size_ext (B:=fun _ => True) (fun x => iff_true_intro (d.active x)),size_all]
  rw [←e]
  exact Nat.le_antisymm (d.s.solid_euler d.connected x) d.flat

end Drawing

theorem reduced [Listed X] (s : Rig X) (p : X → V) (star : locates s p)
    (adj : ∀ u v, G u v ↔ ink s p u v) (live : ∀ x, endAt G (p x))
    (non : Nonempty X) (fit : s.flat) (con : linked G)
    (ne : ∀ v, ¬G v v)
    (simple : ∀ x y, s.t x ≠ x → s.t y ≠ y → p x = p y → p (s.t x) = p (s.t y) → x = y) :
    Nonempty (Drawing G) := by
  have hit (x) : ∃ y : s.Active, Orbit s.r x y.val := by
    obtain ⟨v,c⟩ := live x
    obtain ⟨w,m,q,_⟩ := (adj _ _).mp c
    exact ⟨⟨w,m⟩,(star _ _).mpr q.symm⟩
  obtain ⟨z,zt,orbit,_,active,mass,score⟩ := s.strip hit
  let name := fun x : s.Active => p x.val
  have l : locates z name := fun _ _ => (orbit _ _).trans (star _ _)
  have k (u v) : G u v ↔ ink z name u v := by
    rw [adj]
    constructor
    · rintro ⟨x,h,rfl,rfl⟩
      exact ⟨⟨x,h⟩,active _,rfl,by rw [zt]; rfl⟩
    rintro ⟨x,_,rfl,rfl⟩
    exact ⟨x.val,x.property,rfl,by rw [zt]; rfl⟩
  obtain ⟨x⟩ := non
  obtain ⟨b,_⟩ := hit x
  refine ⟨s.Active,⟨b⟩,z,name,l,k,?_,?_,
    linked_solid l (fun _ _ => (k _ _).mp) (fun x => live x.val) con,?_⟩
  · intro y h
    exact ne _ ((k _ _).mpr ⟨y,active _,rfl,h.symm⟩)
  · intro y w a t
    rw [zt] at t
    exact Subtype.ext (simple _ _ y.property w.property a t)
  rw [Rig.flat,mass,score]
  exact fit

end Reach.Wagner
