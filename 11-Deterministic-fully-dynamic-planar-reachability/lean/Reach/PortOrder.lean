module
public import Reach.TurnPorts

@[expose] public section

/-! The corner face between each consecutive pair of slots. -/
namespace Reach.Ports.Frame
open Flux Tape
variable {V E F : Type} (f : Frame V F E) {L : List E} {U : List V} {W : List F}
    {x y : Dart E}

open Classical

theorem missing (m : ¬f.keep x) :
    site f.side (f.incoming x) = .inl (site f.d (f.r x)) := by
  rw [incoming]
  split
  · change f.coreFace (f.prev x) = _
    have t : f.prev x = f.r x := f.order.perm ((f.pred _).trans (f.skipped m).symm)
    rw [core_small, t]
    rw [prev_site,big_at]
    exact fun h => m (f.kept h)
  · rename_i h
    rw [f.singleton m h,side_rad]

theorem forward (z : f.Rim) :
    site f.side (f.incoming z.val) = f.coreFace z.val := by
  rw [incoming]
  split
  · rename_i h
    exact (f.share_core ((f.big_pair z).mp h) (f.prev_site z.val).symm).symm
  · rename_i h
    rw [f.core_small (fun u => h ((f.big_pair z).mpr u)),side_rad]

theorem facing (a : Dart f.Edge) : site f.side (f.rot a) = site f.side (twin a) := by
  rcases f.darts a with ⟨x,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩
  · change _ = site f.side (f.rad (twin x))
    rw [rotate,side_rad,← f.order.face]
    split
    · rfl
    exact f.missing (by assumption)
  · exact f.forward z
  · exact f.side_rad _

theorem leave_rad (x : Dart E) : Path (Step f.rot) (f.rad x) (f.incoming x) := by
  by_cases g : f.keep x
  · exact (Path.edge (E := Step f.rot) (show f.rot (f.rad x) = f.front ⟨x,g⟩ by
      rw [rotate,dite_eq_left g])).step rfl
  exact .edge (by unfold Step; rw [rotate,dite_eq_right g])

theorem arrive_rad (x : Dart E) : Path (Step f.rot) (f.incoming x) (f.rad x) := by
  rw [incoming]
  split
  · apply Path.edge
    change f.rad (f.r (f.prev x)) = _
    rw [f.pred]
  exact .nil

theorem round (a : Dart f.Edge) :
    Path (Step f.rot) (f.rad (site f.ends a)) a ∧
    Path (Step f.rot) a (f.rad (site f.ends a)) := by
  rcases f.darts a with ⟨x,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩
  · rw [site_rad]; exact ⟨.nil,.nil⟩
  · rw [front_site]
    exact ⟨.edge (by unfold Step; rw [rotate,dite_eq_left z.property]),
      (Path.edge (E := Step f.rot) (show f.rot (f.front z) = f.incoming z.val from rfl)).trans
        (f.arrive_rad _)⟩
  · rw [back_site,← arrive]
    exact ⟨f.leave_rad _,f.arrive_rad _⟩

theorem orders : Orders f.ends f.side f.rot := by
  refine ⟨f.rot_inj,f.fixed,f.facing,?_⟩
  intro a b g
  have h := (f.round a).2
  rw [g] at h
  exact h.trans (f.round b).1

end Reach.Ports.Frame
