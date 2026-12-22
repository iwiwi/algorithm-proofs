module
public import Reach.Stencil

@[expose] public section

/-! The directory and disjointness proofs for a collection of named rotations. -/
namespace Reach.Rotation
open Wagner Flux Tape Model
variable {n : Nat} {G H X Y : Graph n} {x y z : Fin n}
open Thirds Pairs Ports
variable {a : Layout X} {b : Layout Y}

namespace Layout
variable (a : Layout X)

noncomputable def maps := (enum (Island X)).map a.select

theorem on_map {g : Block n} (m : g ∈ a.maps.map Pairs.Map.asGroup) :
    ∃ i, g = a.block i := by
  obtain ⟨d,t,rfl⟩ := List.mem_map.mp m
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp t
  exact ⟨i,rfl⟩

theorem in_map (i : Island X) : a.block i ∈ a.maps.map Pairs.Map.asGroup :=
  List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨_,all i,rfl⟩,rfl⟩

theorem reads : Represents X (a.maps.map Pairs.Map.asGroup) := by
  constructor
  · intro g m
    obtain ⟨i,rfl⟩ := a.on_map m
    exact (a.fitted i).labels
  · intro g m h q u v e
    obtain ⟨i,rfl⟩ := a.on_map m
    obtain ⟨j,rfl⟩ := a.on_map q
    have l := (a.fitted i).used u
    rw [e] at l
    exact congrArg a.block (island_eq l ((a.fitted j).used v))
  · rintro g m u v ⟨z,t,rfl,rfl⟩
    obtain ⟨i,rfl⟩ := a.on_map m
    exact ((a.fitted i).flag _).mp t
  intro x y n e
  have l : ground X x y := ⟨n,.inl e⟩
  let i := island x (X:=X) ⟨y,l⟩
  let g := a.block i
  obtain ⟨z,t⟩ := ((a.fitted i).darts (x,y)).mpr (part_step l)
  exact ⟨g,a.in_map i,_,_,congrArg Prod.fst t,congrArg Prod.snd t,
    z,((a.fitted i).flag z).mpr (by rw [t]; exact e),rfl,rfl⟩

noncomputable def atlas : Atlas X :=
  ⟨a.maps,by rw [maps,List.map_map]; exact a.clean_list (unique _),a.reads⟩

noncomputable def owner (x : Fin n) (u : used X x) := a.block (island x u)
theorem owner_in {x} (u : used X x) : a.owner x u ∈ a.atlas.groups :=
  a.in_map _

theorem owner_fitted {x} (u : used X x) : Fitted (part X x) X a.r a.a (a.owner x u) :=
  a.fitted (island x u)

theorem owner_eq {x y} {u : used X x} {v : used X y} (t : Path (ground X) x y) :
    a.owner x u = a.owner y v :=
  congrArg a.block (label_inj (part_eq t))

theorem owners {g : Block n} (m : g ∈ a.atlas.groups) :
    ∃ x, ∃ u : used X x, g = a.owner x u := by
  obtain ⟨i,rfl⟩ := a.on_map m
  obtain ⟨x,u,e⟩ := island_at i
  exact ⟨x,u,congrArg a.block (label_inj e)⟩

theorem keep_owner (b : Layout Y) {x} {u : used X x} {v : used Y x}
    (eq : part X x = part Y x)
    (bit : ∀ e, active (part X x) e → (active X e ↔ active Y e))
    (rot : ∀ e, active (part X x) e → a.r e = b.r e)
    (slot : ∀ e, active (part X x) e → a.a e = b.a e) :
    a.owner x u = b.owner x v :=
  a.stable b eq bit rot slot

end Layout

end Reach.Rotation
