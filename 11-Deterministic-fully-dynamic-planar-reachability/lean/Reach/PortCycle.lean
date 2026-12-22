module
public import Reach.AlongRim

@[expose] public section

/-! Local orbit of each radial, read either forwards or backwards. -/
namespace Reach.Ports.Frame
open Flux Tape
variable {V E F : Type} (f : Frame V F E) {L : List E} {U : List V} {W : List F}
    {x y : Dart E}

open Classical Naming

theorem out_next (x : Dart E) : f.rot (f.outgoing x) = f.incoming x := by
  unfold outgoing
  split
  · rfl
  · rename_i h; rw [rotate,dite_eq_right h]

theorem rad_prev (x : Dart E) : f.rot (f.undo (f.rad x)) = f.rad x := by
  rw [unrotate]
  split
  · exact congrArg f.rad (f.pred x)
  rename_i h; rw [out_next,incoming,dite_eq_right h]

theorem rad_short (m : f.r (f.r x) = x) :
    f.rot (f.rad x) = f.undo (f.rad x) := by
  have eq : f.r x = f.prev x := (f.is_double false x).mpr m
  by_cases h : f.r x = x
  · exact (f.one_slot h false).trans (f.one_slot h true).symm
  have n : f.keep (f.prev x) ↔ ¬f.keep x := by rw [← eq]; exact f.opposite h m
  by_cases k : f.keep x
  · rw [rotate,dite_eq_left k,unrotate,dite_eq_right (fun g => n.mp g k),outgoing,dite_eq_left k]
  rw [rotate,dite_eq_right k,unrotate,dite_eq_left (n.mpr k),incoming,dite_eq_left (n.mpr k)]

theorem rad_long (m : f.r (f.r x) ≠ x) :
    f.rot (f.rot (f.rad x)) = f.undo (f.rad x) := by
  rw [rotate,dite_eq_left (f.kept m)]
  change f.incoming x = _
  rw [unrotate,dite_eq_left (f.prev_keep m),incoming,dite_eq_left (f.prev_keep m)]

theorem ahead (x : Dart E) (t : Bool) :
    neighbors f.rot t (f.rad x) (f.sideSlot t x) := by
  cases t
  · rfl
  exact f.rad_prev x

theorem behind (x : Dart E) (t : Bool) :
    neighbors f.rot t (f.sideSlot (!t) x) (f.rad x) := by
  cases t
  · exact f.rad_prev _
  rfl

theorem between (m : f.r (f.r x) ≠ x) (t : Bool) :
    neighbors f.rot t (f.sideSlot t x) (f.sideSlot (!t) x) := by
  cases t <;> exact f.rad_long m

theorem short (m : f.r (f.r x) = x) (t : Bool) :
    neighbors f.rot t (f.sideSlot t x) (f.rad x) := by
  cases t
  · change f.rot (f.rot (f.rad x)) = _
    rw [f.rad_short m,f.rad_prev]
  exact f.rad_short m

theorem alternatives (x : Dart E) (t : Bool) (z : Dart f.Edge) (m : site f.ends z = x) :
    z = f.rad x ∨ z = f.sideSlot t x ∨ z = f.sideSlot (!t) x := by
  suffices h : z = f.rad x ∨ z = f.rot (f.rad x) ∨ z = f.undo (f.rad x) by
    cases t
    · exact h
    exact h.imp id Or.symm
  have h := f.at_port x z m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with a|rfl|rfl
  · exact .inl a
  · rw [outgoing]
    split
    · rename_i k
      exact .inr (.inl (by rw [rotate,dite_eq_left k]))
    exact .inl rfl
  · rw [incoming]
    split
    · rename_i k
      exact .inr (.inr (by rw [unrotate,dite_eq_left k]))
    exact .inl rfl

end Reach.Ports.Frame
