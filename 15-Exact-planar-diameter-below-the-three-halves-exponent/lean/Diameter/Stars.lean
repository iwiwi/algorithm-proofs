module

public import Diameter.ClusterQuery

@[expose] public section

/-!
# Incidence lists on a complementary tree

Each nonroot vertex has a row listing the tree darts leaving it.
The opposite root dart has no row. The numerical components of a
row may be in any order.
-/

namespace Diameter.Cluster
open Planar.QCircuit

variable {D F : Type} {A : Layout F D} {t : A.Tree} {P : Ports D} {o : D}
  {node : F → Row D F} {vs : List F} {f n : Nat} {x y : F} {d : D}

structure Stars (t : A.Tree) (node : F → Row D F) : Prop where
  mem : ∀ x, x ≠ t.root → ∀ d, d ∈ (node x).rim ↔ t.on d ∧ A.vertex d = x
  leaf : ∀ x, x ≠ t.root → (node x).plan = .leaf x
  unique : ∀ x, x ≠ t.root → (node x).rim.Nodup
  bound : ∀ x, x ≠ t.root → (node x).rim.length ≤ 3

structure Listing (t : A.Tree) (vs : List F) : Prop where
  once : vs.Nodup
  mem : ∀ x, x ∈ vs ↔ x ≠ t.root

theorem Stars.union (s : Stars t node) (away : ∀ y ∈ vs, y ≠ t.root) :
    d ∈ darts (vs.map node) ↔ t.on d ∧ A.vertex d ∈ vs := by
  rw [mem_darts]
  constructor
  · rintro ⟨u,h,m⟩
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    obtain ⟨a,b⟩ := (s.mem y (away y hy) d).mp m
    exact ⟨a,b.symm ▸ hy⟩
  rintro ⟨a,b⟩
  exact ⟨_,List.mem_map_of_mem b,(s.mem _ (away _ b) d).mpr ⟨a,rfl⟩⟩

theorem Stars.nodup (s : Stars t node) (u : vs.Nodup) (away : ∀ y ∈ vs, y ≠ t.root) :
    (darts (vs.map node)).Nodup := by
  induction vs with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨gap,uniq⟩ := List.nodup_cons.mp u
    have last := fun y (m : y ∈ xs) => away y (.tail _ m)
    rw [List.map_cons,darts_cons,List.nodup_append]
    have away' := away x (.head _)
    refine ⟨s.unique _ away',ih uniq last,?_⟩
    rintro d hd e he rfl
    have := ((s.mem _ away' d).mp hd).2
    exact gap (this ▸ ((s.union last).mp he).2)

theorem Stars.sparse (s : Stars t node) (l : Listing t vs) (I : Index F f) :
    (darts (vs.map node)).length ≤ 2*(vs.map node).length := by
  obtain ⟨xs,_,len,all⟩ := t.size I
  have away := fun y (m : y ∈ vs) => (l.mem y).mp m
  have sub : darts (vs.map node) ⊆ xs :=
    fun d h => (all d).mpr ((s.union away).mp h).1
  have := (s.nodup l.once away).length_le_of_subset sub
  have full : I.list ⊆ t.root::vs := by
    intro y _
    by_cases e : y = t.root
    · rw [e]; exact .head _
    exact .tail _ ((l.mem y).mpr e)
  have bound := I.unique.length_le_of_subset full
  rw [I.length,List.length_cons] at bound
  rw [List.length_map]
  omega

theorem Stars.mate (s : Stars t node) (l : Listing t vs)
    (only : ∀ d, t.on d → A.vertex d = t.root → d = o)
    (m : d ∈ darts (vs.map node)) :
    A.rev d ∈ darts (vs.map node) ∨ A.rev d = o := by
  have away := fun y (m : y ∈ vs) => (l.mem y).mp m
  have on := (t.sym d).mp ((s.union away).mp m).1
  by_cases root : A.vertex (A.rev d) = t.root
  · exact .inr (only _ on root)
  exact .inl ((s.union away).mpr ⟨on,(l.mem _).mpr root⟩)

theorem Stars.short (s : Stars t node) (l : Listing t vs) : Short 0 (vs.map node) := by
  intro x m
  obtain ⟨y,h,rfl⟩ := List.mem_map.mp m
  rw [s.leaf _ ((l.mem _).mp h)]
  exact Nat.le_refl _

theorem mass_single {v : D → Int} (u : vs.Nodup) (hit : x ∈ vs)
    (only : ∀ y ∈ vs, score v (node y) ≠ 0 ↔ y = x) : mass v (vs.map node) = 1 := by
  induction vs with
  | nil => contradiction
  | cons y ys ih =>
    have first := only y (.head _)
    have back := fun z (m : z ∈ ys) => only z (.tail _ m)
    obtain ⟨gap,nod⟩ := List.nodup_cons.mp u
    rw [List.map_cons,mass_cons]
    rcases List.mem_cons.mp hit with rfl|more
    · rw [ite_eq_right (first.mpr rfl)]
      have zero {zs : List (Row D F)} (h : ∀ t ∈ zs, score v t = 0) : mass v zs = 0 := by
        induction zs with
        | nil => rfl
        | cons z zs step =>
          rw [mass_cons,ite_eq_left (h z (.head _)),step (fun a ha => h a (.tail _ ha))]
      have none : mass v (ys.map node) = 0 := by
        apply zero
        intro z m
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp m
        exact Classical.byContradiction (fun h => gap (((back a ha).mp h) ▸ ha))
      rw [none]
    have off : score v (node y) = 0 :=
      Classical.byContradiction (fun h => gap ((first.mp h) ▸ more))
    rw [ite_eq_left off,ih nod more back]

end Diameter.Cluster
