module

public import Diameter.Rotation.QPair

@[expose] public section

/- Adapted from the rotation-system library in
   Breaking the Two-Thirds Barrier for Online Dynamic Planar Distances
   (Apache License 2.0). Modified for Lean 4.37 and the module system.
   See NOTICE and LICENSE. -/

namespace Planar.QCircuit.Layout
open Planar.Target

variable {V D F : Type} {A : Layout V D} {face : D → F} {n h f : Nat}
  {x y z : V} {d e : D}

def Edge (A : Layout V D) (d e : D) := d = e ∨ d = A.rev e

theorem Edge.flip (ok : A.Valid face) (h : A.Edge d e) : A.Edge e d := by
  rcases h with rfl|rfl
  · exact .inl rfl
  · exact .inr (ok.dual _).symm

theorem Edge.rep (ok : A.Valid face) (h : A.Edge d e) : A.Edge (A.rev d) e := by
  rcases h with rfl|rfl
  · exact .inr rfl
  · exact .inl (ok.dual _)

theorem Edge.trans (ok : A.Valid face) {i : D} (h : A.Edge d e) (g : A.Edge e i) :
    A.Edge d i := by
  rcases h with rfl|rfl
  · exact g
  · exact g.rep ok

namespace Tree

inductive Under (a : A.Tree) (x : V) : V → Prop
  | self : Under a x x
  | child (y : V) (ne : y ≠ a.root) (h : Under a x (a.parent y)) : Under a x y

variable {a : A.Tree}

theorem Under.trans (p : a.Under x y) (q : a.Under y z) : a.Under x z := by
  induction q with
  | self => exact p
  | child w hw _ ih => exact .child w hw ih

theorem Under.le (p : a.Under x y) : a.depth x ≤ a.depth y := by
  induction p with
  | self => exact Nat.le_refl _
  | child w hw _ ih => exact Nat.le_trans ih (Nat.le_of_lt (a.less hw))

theorem Under.lt (p : a.Under x y) (ne : x ≠ y) : a.depth x < a.depth y := by
  cases p with
  | self => contradiction
  | child w hw m => exact Nat.lt_of_le_of_lt m.le (a.less hw)

theorem Under.above (p : a.Under x y) (ne : x ≠ y) :
    y ≠ a.root ∧ a.Under x (a.parent y) := by
  cases p with
  | self => contradiction
  | child w hw m => exact ⟨hw,m⟩

theorem Under.compare (p : a.Under x z) (q : a.Under y z) :
    a.Under x y ∨ a.Under y x := by
  induction p with
  | self => exact .inr q
  | child w hw _ ih =>
    by_cases eq : y = w
    · subst y
      exact .inl (.child _ hw (by assumption))
    · exact ih (q.above eq).2

theorem Under.same (p : a.Under x z) (q : a.Under y z)
    (eq : a.depth x = a.depth y) : x = y := by
  apply Classical.byContradiction
  intro ne
  rcases p.compare q with l|r
  · have := l.lt ne; omega
  · have := r.lt (Ne.symm ne); omega

theorem parent_ne (a : A.Tree) (ne : x ≠ a.root) : ¬ a.Under x (a.parent x) :=
  fun e => Nat.not_le_of_lt (a.less ne) e.le

theorem start (a : A.Tree) (x : V) : a.Under a.root x := by
  by_cases eq : x = a.root
  · rw [eq]; exact .self
  · exact .child _ eq (start a (a.parent x))
termination_by a.depth x
decreasing_by exact a.less eq

theorem enter (a : A.Tree) (ne : x ≠ a.root) :
    a.Under x (A.vertex (a.pick x)) ≠ a.Under x (A.End (a.pick x)) := by
  rw [a.origin]
  exact fun e => a.parent_ne ne (Eq.mp e .self)

theorem separate_up (a : A.Tree) (up : a.Up d) (x : V) :
    a.Under x (A.vertex d) ≠ a.Under x (A.End d) ↔ x = A.vertex d := by
  have e : a.parent (A.vertex d) = A.End d := by rw [parent,up.2]
  rw [←e]
  constructor
  · intro diff
    apply Classical.byContradiction
    exact fun ne => diff (propext ⟨fun p => (p.above ne).2,.child _ up.1⟩)
  · rintro rfl
    exact fun h => a.parent_ne up.1 (Eq.mp h .self)

theorem separate (a : A.Tree) (ne : x ≠ a.root) (on : a.on d) :
    a.Under x (A.vertex d) ≠ a.Under x (A.End d) ↔ A.Edge d (a.pick x) := by
  constructor
  · intro diff
    rcases on with up|up
    · have := (a.separate_up up _).mp diff
      exact .inl (by rw [this,up.2])
    · have alt : a.Under x (A.vertex (A.rev d)) ≠ a.Under x (A.End (A.rev d)) := by
        rw [End,a.dual]
        exact Ne.symm diff
      have eq := (a.separate_up up _).mp alt
      exact .inr (by rw [eq,up.2,a.dual])
  · rintro (rfl|rfl)
    · exact a.enter ne
    · rw [End,a.dual]
      exact Ne.symm (a.enter ne)

theorem aside (a : A.Tree) (on : a.on d)
    (ne : ¬ A.Edge d (a.pick x)) :
    a.Under x (A.vertex d) = a.Under x (A.End d) := by
  by_cases root : x = a.root
  · subst x
    exact propext ⟨fun _ => a.start _,fun _ => a.start _⟩
  exact Classical.byContradiction (fun bad => ne ((a.separate root on).mp bad))

end Tree
end Planar.QCircuit.Layout
