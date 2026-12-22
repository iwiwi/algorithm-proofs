module
public import Reach.RailAtlas

@[expose] public section

/-! The level directory is built only for keys present in the list. Nonempty keys correspond exactly to vertex classes. -/
namespace Reach.Rails
open Alg Flux Tape Thirds Bracket
variable {V E F X : Type} {p : Ends V E} {d : Ends F E} {r : Dart E → Dart E}
  {u : E → Nat} {v : V → Nat} {j : Dart E → Nat} {L H : List E} {U : List V} {W : List F}
  {N M : Tree Nat} {S : Foil.Sheet} {T : Foil.Tags} {a : Signal V} {x y z : V}
  {e : E} {w : Dart E} {i k n b : Nat}
variable [DecidableEq V] [DecidableEq E] [DecidableEq F]
  {R C : Foil.Sheet} {o : F → F} {h : Base p d r u v j S T L H U W}

def assign (N : Tree Nat) (S : Foil.Sheet) := S.map fun t => (fromId N t,t)
def groupOf (S : Foil.Sheet) (N : Tree Nat) (i : Nat) := (group (assign N S)).bucket i
def sheet (S : Foil.Sheet) (N : Tree Nat) (i : Nat) := slice N (groupOf S N i)
def nodes (S : Foil.Sheet) (N : Tree Nat) := keys (assign N S)

omit [DecidableEq V] [DecidableEq E] [DecidableEq F] in
theorem in_group (t : Foil.Row) :
    t ∈ groupOf S N i ↔ t ∈ S ∧ fromId N t = i := by
  rw [groupOf,bucket_mem,assign,List.mem_map]
  simp

omit [DecidableEq V] [DecidableEq E] in
theorem grouped (g : Foil.Table p r u v j S) (N i) :
    Class p r u v j N i (groupOf S N i) := by
  intro t; rw [in_group,g.rows]
  constructor
  · rintro ⟨⟨x,rfl⟩,e⟩; exact ⟨x,e,rfl⟩
  rintro ⟨x,h,rfl⟩; exact ⟨⟨_,rfl⟩,h⟩

omit [DecidableEq V] [DecidableEq E] in
theorem key_iff (g : Foil.Table p r u v j S) (e : Bracket.covers p) :
    i ∈ nodes S N ↔ has v N i := by
  rw [nodes,mem_keys]
  constructor
  · rintro ⟨t,m⟩
    obtain ⟨x,h,_⟩ := (grouped g N i t).mp (bucket_mem.mpr m)
    exact ⟨_,h⟩
  rintro ⟨x,rfl⟩
  obtain ⟨w,rfl⟩ := e x
  exact ⟨_,bucket_mem.mp ((grouped g N _ _).mpr ⟨w,rfl,rfl⟩)⟩

theorem node_nd (S N) : (nodes S N).Nodup := unique_nodup _
theorem group_bound (S N i) : (groupOf S N i).length ≤ S.length := by
  simp only [groupOf,bucket_group,List.length_reverse,outgoing,List.length_map]
  exact Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq (List.length_map _))

namespace Base
variable (g : Base p d r u v j S T L H U W)
include g

omit [DecidableEq E] in
theorem key : i ∈ nodes S N ↔ has v N i := key_iff g.tower.table g.tower.complete

theorem atlas (h : i ∈ nodes S (layer S T k)) :
    ∃ o, Site p d r u v j L (block v (layer S T k) i) o (sheet S (layer S T k) i) :=
  g.habitat (g.key.mp h) (grouped g.tower.table _ _)

theorem usable (h : i ∈ nodes S (layer S T k)) :
    Bay.Usable (sheet S (layer S T k) i) :=
  by obtain ⟨_,t⟩ := g.atlas h; exact t.usable

end Base

end Reach.Rails
