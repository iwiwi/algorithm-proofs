module
public import Reach.Retained

@[expose] public section

/-! Inserting a support edge can join two old components, even
when one or both endpoints were isolated. Pay by the new dart
following each broken corner, across all old components at once. -/
namespace Reach.Pairs
open Thirds Tape Flux Ports Naming Model
variable {n k i : Nat} {X Y Z : Graph n} {a : Atlas X} {b : Atlas Y} {D R : PredV Nat}
  {V E : Type} {g h : Group n V E} {G H A F : List (Group n V E)}
  {c d : Component n}

def interrupted (G : List (Group n V E)) (d : Component n) (y : d.ports) (v : Nat) :=
  ∃ g, g ∈ G ∧ ∃ x z, g.c.a x = d.a z ∧ d.f.r z = y ∧
    (g.c.a x = v ∨ g.c.a (g.c.f.r x) = v)

theorem name_group (s : clean G) (m : g ∈ G) (q : h ∈ G) {x y}
    (l : g.c.a x = h.c.a y) : g = h := by
  apply Classical.byContradiction
  intro z
  have u := dom_port g.c x
  rw [l] at u
  exact separate s m q z _ u (dom_port _ _)

theorem two_marks (s : clean G) (d : Component n) (y : d.ports) :
    Budget (interrupted G d y) 2 := by
  by_cases m : ∃ v, interrupted G d y v
  · obtain ⟨_,g,w,x,z,a,rfl,_⟩ := m
    refine ⟨[g.c.a x,g.c.a (g.c.f.r x)],Nat.le_refl _,?_⟩
    rintro v ⟨h,u,t,q,b,e,j⟩
    obtain rfl := d.f.order.perm e
    obtain rfl := name_group s w u (a.trans b.symm)
    obtain rfl := g.c.inject (a.trans b.symm)
    exact List.mem_cons.mpr (j.symm.elim
      (fun k => .inr (List.mem_singleton.mpr k.symm)) (fun k => .inl k.symm))
  exact ⟨[],Nat.zero_le _,fun _ u => (m ⟨_,u⟩).elim⟩

def breakMarks (G : List (Group n V E)) (d : Component n) (e : d.E) (v : Nat) :=
  (∃ y : d.ports, y.1 = e ∧ d.a y = v) ∨
  ∃ y : d.ports, y.1 = e ∧ interrupted G d y v

theorem six (s : clean G) (d : Component n) (e : d.E) :
    Budget (breakMarks G d e) 6 := by
  have z : Budget (fun y : d.ports => y.1 = e) 2 := by
    refine ⟨[(e,false),(e,true)],Nat.le_refl _,?_⟩
    rintro ⟨f,b⟩ h
    change f = e at h; subst f; cases b <;> simp
  exact (push z d.a (fun _ m => m)).union (neighborhood z _ (two_marks s d))

theorem breakEdits (w : g ∈ G) {u : g.c.ports → d.ports} {e : d.E}
    (q : OneArc g.c.f d.f g.c.M d.M g.c.a d.a u e) :
    changesAt g.c d (breakMarks G d e) ∧ changesAt d g.c (breakMarks G d e) := by
  let S := fun x => (d.f.r (u x)).1 = e
  have l : Inserts g.c.f d.f g.c.M d.M g.c.a d.a u S :=
    ⟨q.labels,q.mate,q.flags,fun x t => (q.after x).resolve_right t⟩
  let R := fun _ : Nat => False
  have t := l.splice d.inject R
  have f (v : Nat) (a : Ports.affected g.c.f g.c.a S R v) : breakMarks G d e v := by
    rcases a with h|⟨x,b,k⟩
    · exact h.elim
    exact .inr ⟨_,b,g,w,_,_,q.labels x,rfl,k⟩
  have x : changesAt g.c d (Ports.affected g.c.f g.c.a S R) :=
    ⟨_,t.edit g.c.inject d.inject⟩
  have y : changesAt d g.c (Ports.affected g.c.f g.c.a S R) :=
    ⟨_,t.inverse g.c.inject d.inject⟩
  exact ⟨x.more f,y.more f⟩

end Reach.Pairs
