module
public import Reach.OneSupport

@[expose] public section

/-! From logical incidence changes to the two directions of one archive join. -/
namespace Reach.Rotation
open Wagner Flux Tape Model
variable {n : Nat} {G H X Y : Graph n} {x y z : Fin n}
open Thirds Pairs Ports
variable {a : Layout X} {b : Layout Y}

namespace Layout
variable (a : Layout X)
open Classical in
noncomputable def maybe (x : Fin n) :=
  if m : used X x then [a.owner x m] else []

theorem maybe_length (x) : (a.maybe x).length ≤ 1 := by
  unfold maybe; split <;> simp

theorem maybe_in (p : Path (ground X) z x) (m : used X z) :
    a.owner z m ∈ a.maybe x := by
  have u : used X x := out_walk (ground_both X) m p
  rw [maybe,dite_eq_left u]
  exact List.mem_singleton.mpr (a.owner_eq p)

theorem contains_key {e} (m : live X e) :
    ∃ g, g ∈ a.atlas.groups ∧ ∃ z, key g z = e := by
  have u : used X e.1 := ⟨_,m⟩
  exact ⟨_,a.owner_in u,((a.owner_fitted u).darts e).mpr (part_step m)⟩

end Layout

namespace Gain
variable (t : Gain a b x y)
include t

theorem join : ∃ h e, Join a.atlas.groups b.atlas.groups h e := by
  have m : used Y x := ⟨_,t.added⟩
  have u := b.owner_fitted m
  obtain ⟨z,e⟩ := (u.darts (x,y)).mpr (part_step t.added)
  refine ⟨_,z.1,b.owner_in m,fun _ p q => t.arrives p q m,?_,?_,?_⟩
  · refine ⟨a.maybe x ++ a.maybe y,?_,?_⟩
    · rw [List.length_append]
      exact Nat.add_le_add (a.maybe_length x) (a.maybe_length y)
    intro g p q
    obtain ⟨w,j,rfl,h⟩ := t.leaves p q
    exact List.mem_append.mpr (h.imp (fun e => a.maybe_in e j) (fun e => a.maybe_in e j))
  · intro g p q
    obtain ⟨w,j,rfl,h⟩ := t.leaves p q
    refine port_insert (a.owner_fitted j) u (t.toGains.enlarged h) z
      (fun _ m => t.flag _ m.2.2) (fun _ m => t.slot _ m.2.2) ?_
    intro f i
    rw [e]; exact t.turn f i.2.2
  intro w diff
  have v : live Y (key _ w) := (u.edge w).2.2
  have k : live X (key _ w) := (t.just _ v).resolve_right (fun f => diff (matched_edge u
    (by rw [e]; exact f)))
  have p : used X (key _ w).1 := ⟨_,k⟩
  have l := a.owner_fitted p
  obtain ⟨i,g⟩ := (l.darts _).mpr (part_step k)
  refine ⟨_,a.owner_in p,i,?_⟩
  rw [u.name,l.name,g,t.slot _ k]

theorem adds : PlaneSteps a.atlas b.atlas 6 := by
  obtain ⟨h,e,u⟩ := t.join
  exact .insert u

theorem removes : PlaneSteps b.atlas a.atlas 6 := by
  obtain ⟨h,e,u⟩ := t.join
  exact .erase u

end Gain

end Reach.Rotation
