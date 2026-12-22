module
public import Reach.PortEuler

@[expose] public section

/-! Edge and face labelling of the port map. -/
namespace Reach.Ports.Frame
open Flux Tape
variable {V E F : Type} (f : Frame V F E) {L : List E} {U : List V} {W : List F}
    {x y : Dart E}

def ends : Ends (Dart E) f.Edge
  | .inl e => ((e,false),(e,true))
  | .inr z => (z.val,f.r z.val)

def dir (b : Signal (Dart E)) : Signal (Dart f.Edge)
  | (.inl e,a) => b (e,a)
  | (.inr _,_) => true

open Classical in
noncomputable def coreFace (x : Dart E) : f.Face :=
  if l : f.big (site f.p x) then .inr ⟨site f.p x,l⟩ else .inl (site f.d x)

noncomputable def side : Ends f.Face f.Edge
  | .inl e => (.inl (f.d e).1,.inl (f.d e).2)
  | .inr z => (.inl (site f.d (f.r z.val)),f.coreFace z.val)

def rad (x : Dart E) : Dart f.Edge := (.inl x.1,x.2)
def front (z : f.Rim) : Dart f.Edge := (.inr z,false)
def back (z : f.Rim) : Dart f.Edge := (.inr z,true)

theorem site_rad (x : Dart E) : site f.ends (f.rad x) = x := by
  rcases x with ⟨_,b⟩; cases b <;> rfl

theorem side_rad (x : Dart E) : site f.side (f.rad x) = .inl (site f.d x) := by
  rcases x with ⟨_,b⟩; cases b <;> rfl

theorem front_site (z : f.Rim) : site f.ends (f.front z) = z.val := rfl
theorem back_site (z : f.Rim) : site f.ends (f.back z) = f.r z.val := rfl

theorem darts (z : Dart f.Edge) :
    (∃ x, z = f.rad x) ∨ (∃ t, z = f.front t) ∨ (∃ t, z = f.back t) := by
  rcases z with ⟨e|x,b⟩
  · exact .inl ⟨(e,b),rfl⟩
  cases b
  · exact .inr (.inl ⟨x,rfl⟩)
  · exact .inr (.inr ⟨x,rfl⟩)

theorem loopless : Thirds.simpleEnds f.ends := by
  rintro (e|z)
  · simp [ends]
  exact Ne.symm z.property.1

theorem big_pair (z : f.Rim) : f.keep (f.prev z.val) ↔ f.big (site f.p z.val) := by
  rw [f.big_at]
  constructor
  · intro g t
    have e := f.order.perm ((f.pred z.val).trans t.symm)
    rw [e] at g
    exact (f.opposite z.property.1 t).mp g z.property
  exact fun g => f.prev_keep g

theorem core_small (h : ¬f.big (site f.p x)) : f.coreFace x = .inl (site f.d x) := by
  classical
  rw [coreFace,dite_eq_right h]

theorem core_big (h : f.big (site f.p x)) : f.coreFace x = .inr ⟨site f.p x,h⟩ := by
  classical
  rw [coreFace,dite_eq_left h]

theorem share_core (h : f.big (site f.p x)) (m : site f.p x = site f.p y) :
    f.coreFace x = f.coreFace y := by
  rw [f.core_big h,f.core_big (show f.big (site f.p y) from m ▸ h)]
  exact congrArg Sum.inr (Subtype.ext m)

end Reach.Ports.Frame
