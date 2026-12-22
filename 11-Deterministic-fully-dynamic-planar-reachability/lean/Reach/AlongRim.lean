module
public import Reach.ImportOld

@[expose] public section

/-! The immediate successor and predecessor of a radial dart.
At logical degree two they are the same dart, whatever the rank test. -/
namespace Reach.Ports.Frame
open Flux Tape
variable {V E F : Type} (f : Frame V F E) {L : List E} {U : List V} {W : List F}
    {x y : Dart E}

open Classical

def prevOrNext (t : Bool) (x : Dart E) := if t then f.prev x else f.r x
noncomputable def sideSlot (t : Bool) (x : Dart E) :=
  if t then f.undo (f.rad x) else f.rot (f.rad x)

theorem prev_fixed (z : f.r x = x) : f.prev x = x := by
  apply f.order.perm; rw [f.pred,z]

theorem prev_neq (z : f.r x ≠ x) : f.prev x ≠ x :=
  fun e => z ((congrArg f.r e.symm).trans (f.pred x))

theorem is_single (t : Bool) (x : Dart E) : f.prevOrNext t x = x ↔ f.r x = x := by
  cases t
  · exact Iff.rfl
  exact ⟨fun e => (congrArg f.r e.symm).trans (f.pred x),fun e => f.prev_fixed e⟩

theorem is_double (t : Bool) (x : Dart E) :
    f.prevOrNext t x = f.prevOrNext (!t) x ↔ f.r (f.r x) = x := by
  have z : f.r x = f.prev x ↔ f.r (f.r x) = x :=
    ⟨fun e => (congrArg f.r e).trans (f.pred _),fun e => f.order.perm (e.trans (f.pred x).symm)⟩
  cases t
  · exact z
  exact eq_comm.trans z

theorem one_slot (m : f.r x = x) (t : Bool) : f.sideSlot t x = f.rad x := by
  have h : ¬f.keep x := fun k => k.1 m
  cases t
  · rw [sideSlot,ite_eq_right (by decide),rotate,dite_eq_right h,incoming]
    exact dite_eq_right (by rw [f.prev_fixed m]; exact h)
  rw [sideSlot,ite_eq_left rfl,unrotate,dite_eq_right (by rw [f.prev_fixed m]; exact h),
    outgoing,dite_eq_right h]

theorem forward_slot (m : f.r x ≠ x) :
    (∃ k : f.keep x, f.rot (f.rad x) = f.front ⟨x,k⟩) ∨
    ∃ k : f.keep (f.r x), f.rot (f.rad x) = f.back ⟨_,k⟩ ∧ f.r (f.r x) = x := by
  rw [rotate]
  split
  · exact .inl ⟨by assumption,rfl⟩
  rename_i h
  have t := f.skipped h
  have v := f.alternative h m
  have a := (f.is_double false x).mpr t
  change f.r x = f.prev x at a
  exact .inr ⟨v,by
    rw [incoming,dite_eq_left (show f.keep (f.prev x) from a ▸ v)]
    exact congrArg f.back (Subtype.ext a.symm),t⟩

theorem backward_slot (m : f.r x ≠ x) :
    (∃ k : f.keep (f.prev x), f.undo (f.rad x) = f.back ⟨_,k⟩) ∨
    ∃ k : f.keep x, f.undo (f.rad x) = f.front ⟨x,k⟩ ∧ f.prev x = f.r x := by
  rw [unrotate]
  split
  · exact .inl ⟨by assumption,rfl⟩
  rename_i h
  have k : f.keep x := Classical.byContradiction (fun n => m (f.singleton n h))
  have z := f.skipped h
  rw [f.pred] at z
  exact .inr ⟨k,by rw [outgoing,dite_eq_left k],z.symm⟩

theorem slot_info (m : f.r x ≠ x) (t : Bool) (b : Signal (Dart E)) :
    site f.ends (f.sideSlot t x) = x ∧
    site f.ends (twin (f.sideSlot t x)) = f.prevOrNext t x ∧
    f.dir b (f.sideSlot t x) = true ∧ f.dir b (twin (f.sideSlot t x)) = true := by
  cases t
  · rw [sideSlot,ite_eq_right (by decide)]
    rcases f.forward_slot m with ⟨k,l⟩|⟨k,l,z⟩ <;> rw [l]
    · exact ⟨rfl,rfl,rfl,rfl⟩
    · exact ⟨z,rfl,rfl,rfl⟩
  rw [sideSlot,ite_eq_left rfl]
  rcases f.backward_slot m with ⟨k,l⟩|⟨k,l,z⟩ <;> rw [l]
  · exact ⟨f.pred _,rfl,rfl,rfl⟩
  exact ⟨rfl,z.symm,rfl,rfl⟩

end Reach.Ports.Frame
