module
public import Reach.OneArc

@[expose] public section

/-! Current components before taking ports. The carrier supplied
to the forest controller consists of named ports and their possible
unordered pairs. The assignment of local contact places is separate. -/
namespace Reach.Ports
open Flux Tape Thirds Naming Cost Model
open Classical
variable {n : Nat}

structure Component (n : Nat) : Type 1 where
  V : Type
  F : Type
  E : Type
  [eqV : DecidableEq V]
  [eqF : DecidableEq F]
  [eqE : DecidableEq E]
  f : Frame V F E
  U : List V
  W : List F
  L : List E
  M : Signal (Dart E)
  a : Dart E → Nat
  sphere : Sphere f.p f.d L U W
  simple : Simple f.p
  labels : ∀ e, e ∈ L
  root : Nonempty E
  inject : Inject a
  limit : ∀ x, a x < 6*n
  size : U.length ≤ n

attribute [instance] Component.eqV Component.eqF Component.eqE

namespace Component
variable (c : Component n)
abbrev ports := Dart c.E
abbrev Tree := VertexTree c.ports
abbrev Alloc := Dart c.f.Edge → Nat
abbrev support := byName c.f.ends c.a
noncomputable abbrev dual := bySide c.f.ends c.a c.f.side
noncomputable abbrev order := byOrder c.f.ends c.a c.f.rot
abbrev bits := byDir c.f.ends c.a (c.f.dir c.M)
abbrev address (g : c.Alloc) := byPoint c.f.ends c.a g
noncomputable abbrev edges := c.f.labels c.L
noncomputable abbrev faces := c.f.faces c.U c.W
abbrev permute := orderBit c.f.ends c.a
abbrev places (g : c.Alloc) := Assigned c.f.ends g
noncomputable def shape (z : c.Tree) := z.display (c.address fun _ => 0)

theorem shape_eq (z : c.Tree) (g : c.Alloc) : z.display (c.address g) = c.shape z := by
  unfold shape
  induction z with
  | leaf => rfl
  | fork _ _ ih =>
    rw [VertexTree.display,VertexTree.display]
    exact congrArg _ (funext ih)

theorem plane : Sphere c.support c.dual c.edges (allDarts c.L) c.faces :=
  Naming.sphere c.permute c.f.orders (c.f.sphere c.sphere c.labels c.root) (c.f.labels_all c.labels)

theorem ordered : Orders c.support c.dual c.order := reorient c.permute c.f.orders

theorem regular : Cubic c.support c.edges :=
  subcubic c.permute (c.f.cubic c.sphere.labels)

theorem loopless : simpleEnds c.support := Naming.loopless _ c.f.loopless

theorem all : ∀ e, e ∈ c.edges := c.f.labels_all c.labels

theorem order_size : (allDarts c.L).length ≤ 6*n := by
  rw [all_length]
  have := planar_size c.simple c.f.order c.sphere c.labels
  have := c.size
  omega

theorem assign {T : Places} (ok : Valid T) :
    ∃ g : c.Alloc, c.places g ∧ preserves T c.f.ends c.a g :=
  Naming.assign ok c.inject (c.f.simple c.simple) (c.f.cubic c.sphere.labels) c.all

theorem encode {g : c.Alloc} (h : c.places g) :
    ∃ T : Places, Valid T ∧ covers T c.f.ends c.a g :=
  Naming.encode c.inject (c.f.simple c.simple) h

theorem location {g : c.Alloc} (h : c.places g) :
    Inject (c.address g) ∧ ∀ x, c.address g x < 4*(6*n) :=
  ⟨point_inj c.inject (remap_slots h _),addresses (remap_slots h _) c.limit⟩

theorem expand :
    ∃ i, Expansion (graphOf c.f.p c.M) (graphOf c.support c.bits) i (site c.f.p) := by
  obtain ⟨i,e⟩ := c.f.representative c.sphere.connected c.root
  rw [bits,support,byName,byDir,Naming.directed]
  exact ⟨i,c.f.expand c.M e⟩

end Component
end Reach.Ports
