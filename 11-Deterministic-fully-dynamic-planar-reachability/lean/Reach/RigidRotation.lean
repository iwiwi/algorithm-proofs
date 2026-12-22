module
public import Reach.FirmCorner

@[expose] public section

/-! Uniqueness of simple spherical rotations up to a single global reversal. -/
namespace Reach.Rigidity
open Wagner Flux Tape Model
variable {n : Nat} {G : Graph n}

variable (k : Firm G) (d w : Drawing G) {x y : d.X}

include k

theorem along_edge (p : direct d w x) : direct d w (d.s.t x) := by
  obtain ⟨v,e⟩ := onto_inj (f:=d.s.r) d.s.perm x
  have t : direct d w v := (star_parity k d w _).mpr (by rwa [e])
  obtain ⟨g,h,_⟩ := facial k d w x
  have l : arc d x v := (arc_at _ _ _).mpr (.inr (by rw [e]; exact same.here _ _))
  have r : arc d x (d.s.r v) := .inl (by rw [e]; exact same.here _ _)
  have j : same w g (send d w x) := by
    rcases orient k d w ((h _).mp l) ((h _).mp r) with ⟨i,q⟩|⟨i,_⟩
    · rw [show w.s.r (send d w v) = _ from i,e] at q
      exact q
    exact (exclusive k d w t i).elim
  have a : arc d x (d.s.t x) := arc.mate d (.inl (same.here d _))
  have b : arc d x (d.s.r (d.s.t x)) := .inl (same.next d _)
  rcases orient k d w ((h _).mp a) ((h _).mp b) with ⟨i,_⟩|⟨_,q⟩
  · exact i
  rw [send_mate] at q
  exact (other_side k w _ ((same.sym w j).chain w q)).elim

theorem global_parity (p : direct d w x) (y : d.X) : direct d w y := by
  have t := d.connected x y
  induction t with
  | nil => exact p
  | @step a b _ e ih =>
    rcases e with rfl|rfl
    · exact (star_parity k d w _).mp ih
    exact along_edge k d w ih

theorem whitney : (∀ z, direct d w z) ∨ (∀ z, mirror d w z) := by
  by_cases p : ∃ z, direct d w z
  · obtain ⟨z,h⟩ := p
    exact .inl (global_parity k d w h)
  right; intro x
  exact (choice_at k d w _).resolve_left (fun t => p ⟨_,t⟩)

end Reach.Rigidity
