module
public import Reach.RegionSwap

@[expose] public section

/-! An insertion can use any new rotation on the joined component. Deleting the proposed edge identifies the exact pre-insertion rotation to compare. -/
namespace Reach.Rotation
open Wagner Flux Tape Model
variable {n : Nat} {G H X Y : Graph n} {x y z : Fin n}
open Thirds Pairs Ports
variable {a : Layout X} {b : Layout Y}

namespace Gains
variable (u : Gains X Y x y)
include u

theorem here {z} : Path (ground Y) x z ↔ near X x y z := by
  refine ⟨fun p => Classical.byContradiction fun n => ?_,u.close⟩
  exact n (.inl (u.far_path n ((ground_both Y).rev p)))

theorem propose (a : Layout X) {r} (w : valid Y r) : valid Y (pasteAt Y x a.r r) := by
  intro z m
  by_cases p : Path (ground Y) x z
  · obtain ⟨d,t⟩ := w z m
    exact ⟨d,agree_part t (fun _ f => (ite_eq_left (p.trans f.1)).symm)⟩
  have off := mt u.here.mpr p
  obtain ⟨d,t⟩ := a.top z (u.down off m)
  have j := u.far_eq off
  rw [←j]
  refine ⟨d,agree_part t ?_⟩
  intro e v
  exact (ite_eq_right (fun g => p (g.trans ((ground_both Y).rev (u.rise v.1))))).symm

theorem skip_far (a : Layout X) (r) (e) (m : live X e) (p : ¬near X x y e.1) :
    a.r e = skip x y (pasteAt Y x a.r r) e := by
  have t := mt u.here.mp p
  have s := (u.is_new _ (u.more _ (a.top.next m).1)).mp
  rw [skip,show pasteAt Y x a.r r e = a.r e from ite_eq_right t,
    ite_eq_right (fun h => s h (a.top.next m).1)]

theorem install (a : Layout X) (legal : planar Y) {r} (v : valid Y r)
    {t L} (c : Cuts (ground X) a.r (skip x y (pasteAt Y x a.r r)) t L) :
    ∃ b : Layout Y, b.r = pasteAt Y x a.r r ∧
      (∀ e, live X e → a.a e = b.a e) ∧
      ∃ k, k ≤ 4*L.length+8 ∧ PlaneSteps a.atlas b.atlas k := by
  obtain ⟨b,h,q⟩ := keep_addresses a.slots legal
  let g : Layout Y := ⟨_,b,u.propose a v,h⟩
  have keep (e) (m : live X e) : a.a e = g.a e := q _ m (u.more _ m)
  obtain ⟨d,f,s,z⟩ := u.remove g
  have off (e) (m : live X e) (p : ¬near X x y e.1) : a.r e = d.r e :=
    (u.skip_far a r _ m p).trans (congrFun f.symm _)
  have cuts : Cuts (ground X) a.r d.r t L := by rw [f]; exact c
  obtain ⟨i,hp,j⟩ := two_reorders x y
    (fun e m => (keep _ m).trans (congrFun s.symm e)) off cuts
  exact ⟨g,rfl,keep,_,by omega,j.chain z.adds⟩

theorem accept (a : Layout X) (legal : planar Y) :
    ∃ b : Layout Y, ∃ k, k ≤ 24*n+8 ∧ PlaneSteps a.atlas b.atlas k := by
  obtain ⟨r,v⟩ := initial_rotation legal
  obtain ⟨l,s⟩ := listing (live X)
  have mx : l.length ≤ 6*n := by
    have q := size_mono (A:=live X) (B:=live Y) u.more
    rw [s.size_eq] at q
    exact Nat.le_trans q (port_capacity legal)
  have cuts : Cuts (ground X) a.r (skip x y (pasteAt Y x a.r r)) (fun _ => false) l :=
    ⟨fun _ _ => rfl, fun e h q => (q ((s.2 _).mpr h)).elim⟩
  obtain ⟨b,_,_,k,z,w⟩ := u.install a legal v cuts
  exact ⟨b,k,by omega,w⟩

end Gains

end Reach.Rotation
