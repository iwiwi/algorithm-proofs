module
public import Reach.PortDarts

@[expose] public section

/-! Cyclic order at each port and its local inverse. -/
namespace Reach.Ports.Frame
open Flux Tape
variable {V E F : Type} (f : Frame V F E) {L : List E} {U : List V} {W : List F}
    {x y : Dart E}

open Classical
noncomputable def outgoing (x : Dart E) : Dart f.Edge :=
  if h : f.keep x then f.front ⟨x,h⟩ else f.rad x
noncomputable def incoming (x : Dart E) : Dart f.Edge :=
  if h : f.keep (f.prev x) then f.back ⟨f.prev x,h⟩ else f.rad x

noncomputable def rot : Dart f.Edge → Dart f.Edge
  | (.inl e,b) => if h : f.keep (e,b) then f.front ⟨(e,b),h⟩ else f.incoming (e,b)
  | (.inr z,false) => f.incoming z.val
  | (.inr z,true) => f.rad (f.r z.val)

noncomputable def undo : Dart f.Edge → Dart f.Edge
  | (.inl e,b) => if h : f.keep (f.prev (e,b)) then f.back ⟨_,h⟩ else f.outgoing (e,b)
  | (.inr z,false) => f.rad z.val
  | (.inr z,true) => f.outgoing (f.r z.val)

theorem rotate (x : Dart E) :
    f.rot (f.rad x) = if h : f.keep x then f.front ⟨x,h⟩ else f.incoming x := rfl
theorem unrotate (x : Dart E) : f.undo (f.rad x) =
    if h : f.keep (f.prev x) then f.back ⟨_,h⟩ else f.outgoing x := rfl

theorem undo_in (x : Dart E) : f.undo (f.incoming x) = f.outgoing x := by
  rw [incoming]
  split
  · change f.outgoing (f.r (f.prev x)) = _; rw [f.pred]
  · rename_i h; rw [unrotate,dite_eq_right h]

theorem arrive (z : f.Rim) : f.incoming (f.r z.val) = f.back z := by
  unfold incoming
  split
  · exact congrArg f.back (Subtype.ext (f.next_prev z.val))
  · rename_i h
    rw [f.next_prev] at h
    exact (h z.property).elim

theorem undone (v : Dart f.Edge) : f.undo (f.rot v) = v := by
  rcases f.darts v with ⟨x,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩
  · rw [rotate]
    split
    · rfl
    · rename_i h; rw [undo_in,outgoing,dite_eq_right h]
  · change f.undo (f.incoming z.val) = _
    rw [undo_in,outgoing,dite_eq_left z.property]
  · change f.undo (f.rad (f.r z.val)) = _
    rw [unrotate]
    split
    · exact congrArg f.back (Subtype.ext (f.next_prev _))
    · rename_i h; rw [f.next_prev] at h; exact (h z.property).elim

theorem rot_inj : Inject f.rot := by
  intro a b h
  exact (f.undone a).symm.trans ((congrArg f.undo h).trans (f.undone b))

theorem anchor (x : Dart E) : site f.ends (f.incoming x) = x := by
  rw [incoming]
  split
  · exact f.pred x
  exact f.site_rad x

theorem fixed (a : Dart f.Edge) : site f.ends (f.rot a) = site f.ends a := by
  rcases f.darts a with ⟨x,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩
  · rw [rotate,site_rad]
    split
    · rfl
    exact f.anchor _
  · exact f.anchor _
  · exact f.site_rad _

theorem at_port (x : Dart E) (z : Dart f.Edge) (h : site f.ends z = x) :
    z ∈ [f.rad x, f.outgoing x, f.incoming x] := by
  subst x
  rcases f.darts z with ⟨y,rfl⟩|⟨v,rfl⟩|⟨v,rfl⟩
  · rw [site_rad]; exact .head _
  · rw [front_site,outgoing,dite_eq_left v.property]; exact .tail _ (.head _)
  · rw [back_site,arrive]; exact .tail _ (.tail _ (.head _))

theorem cubic [DecidableEq E] (nd : L.Nodup) : Cubic f.ends (f.labels L) := by
  intro x
  rw [← block_star,List.length_map]
  have h : (blockAt f.ends (f.labels L) x).Nodup :=
    (Thirds.darts_unique (f.labels_nd nd)).sublist List.filter_sublist
  exact Same.smaller h (fun z t => f.at_port x z (of_decide_eq_true (List.mem_filter.mp t).2))

end Reach.Ports.Frame
