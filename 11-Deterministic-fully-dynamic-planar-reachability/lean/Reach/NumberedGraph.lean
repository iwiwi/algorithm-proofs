module
public import Reach.LightCost

@[expose] public section

/-! Numerical names for a finite undirected multigraph. Both orientations are present with the same edge name. Lists may repeat records. -/
namespace Reach.Cotree
open Flux Portal Alg Word
variable {V P E : Type} {d : Ends V E} {p : Ends P E} {L F : List E}
  {r x y z : V} {e b : E} {U : List P} {W : List V} {v : V → Nat} {u : E → Nat}
  {i j k m n R : Nat}

abbrev Item := Nat × Nat × Nat
abbrev Items := List Item

def erase (G : Items) : Wave.Arcs := G.map fun a => (a.1,a.2.1)

structure Image (d : Ends V E) (L : List E) (v : V → Nat) (u : E → Nat) (G : Items) : Prop where
  one : Inject v
  distinct : Inject u
  mem : ∀ a, a ∈ G ↔ ∃ x y e, e ∈ L ∧ joins d e x y ∧ (v x,v y,u e) = a

variable {G : Items}
namespace Image
variable (c : Image d L v u G)
include c

theorem record (k : e ∈ L) (h : joins d e x y) : (v x,v y,u e) ∈ G :=
  (c.mem _).mpr ⟨x,y,e,k,h,rfl⟩

theorem occurrence (a : (v x,v y,u e) ∈ G) : e ∈ L ∧ joins d e x y := by
  obtain ⟨w,h,f,m,q,g⟩ := (c.mem _).mp a
  simp only [Prod.mk.injEq] at g
  rw [←c.one g.1,←c.one g.2.1,←c.distinct g.2.2]
  exact ⟨m,q⟩

theorem labels (a : Wave.arc (erase G) i j) :
    ∃ x y, whole d L x y ∧ v x = i ∧ v y = j := by
  obtain ⟨m,w,eq⟩ := List.mem_map.mp a
  obtain ⟨x,y,e,k,h,rfl⟩ := (c.mem _).mp w
  exact ⟨_,_,⟨_,k,h⟩,congrArg Prod.fst eq,congrArg Prod.snd eq⟩

theorem edge (h : whole d L x y) : Wave.arc (erase G) (v x) (v y) := by
  obtain ⟨e,k,a⟩ := h
  exact List.mem_map.mpr ⟨_,c.record k a,rfl⟩

theorem back (a : Wave.arc (erase G) (v x) (v y)) : whole d L x y := by
  obtain ⟨w,h,k,i,j⟩ := c.labels a
  rw [←c.one i,←c.one j]
  exact k

theorem right (a : Wave.arc (erase G) (v x) j) :
    ∃ y, whole d L x y ∧ v y = j := by
  obtain ⟨z,y,h,u,t⟩ := c.labels a
  exact ⟨y,c.one u ▸ h,t⟩

theorem path (q : Path (whole d L) x y) : Path (Wave.arc (erase G)) (v x) (v y) :=
  q.map v (fun _ _ h => Path.edge (c.edge h))

theorem legal (w : Universe W) : DF.Input (erase G) (W.map v) := by
  intro i j t
  obtain ⟨x,y,k,rfl,rfl⟩ := c.labels t
  exact ⟨List.mem_map_of_mem (w.all x),c.edge (symmetric _ _ _ _ k)⟩

end Image

end Reach.Cotree
