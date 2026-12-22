module
public import Reach.NumberedLevels

@[expose] public section

/-! Restrict the same records to horizontal arcs, retaining their original labels. Rootedness of the DFS is the computable representative test. -/
namespace Reach.Cotree
open Flux Portal Alg Word
variable {V P E : Type} {d : Ends V E} {p : Ends P E} {L F : List E}
  {r x y z : V} {e b : E} {U : List P} {W : List V} {v : V → Nat} {u : E → Nat}
  {i j k m n R : Nat}

def equalTest (T : Tree Nat) (R i : Nat) (a : Item) :=
  let h := Distance.level T a.1
  decide (h%R=i) && decide (h=Distance.level T a.2.1)

def band (T : Tree Nat) (R i : Nat) (G : Items) := G.filter (equalTest T R i)

def horiz (G : Items) (W : List Nat) := DF.visit (erase G) W

variable {G : Items} {A : DF.State}

theorem mark_iff {l : V → Nat} (a : e ∈ L) (h : joins d e x y) :
    e ∈ selected d L l R i ↔ l x % R = i ∧ l x = l y := by
  rw [selected,List.mem_filter,and_iff_right a,decide_eq_true_eq]
  rcases h with h|h
  · rw [h]
  rw [h]
  simp only
  grind

namespace Image
variable (c : Image d L v u G)
include c

theorem at_band (T : Tree Nat) (R i : Nat) :
    Image d (selected d L (Distance.level T ∘ v) R i) v u (band T R i G) := by
  refine ⟨c.one,c.distinct,?_⟩
  intro a
  rw [band,List.mem_filter,c.mem]
  constructor
  · rintro ⟨⟨x,y,e,m,h,rfl⟩,k⟩
    refine ⟨x,y,e,(mark_iff m h).mpr ?_,h,rfl⟩
    simpa [equalTest] using k
  rintro ⟨x,y,e,m,h,rfl⟩
  have p := (List.mem_filter.mp m).1
  exact ⟨⟨x,y,e,p,h,rfl⟩,by simpa [equalTest] using (mark_iff p h).mp m⟩

theorem roots (w : Universe W) (x : V) :
    ∃ r : V, DF.Root (horiz G (W.map v)) (v r) ∧ DF.anc (horiz G (W.map v)) (v r) (v x) := by
  have h := DF.seeded (erase G) (List.mem_map_of_mem (f:=v) (w.all x))
  obtain ⟨a,t,k⟩ := (c.legal w).first.root_at h
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp (DF.root_visited rfl t)
  exact ⟨r,t,k⟩

theorem descends (a : DF.Forest A (erase G)) (k : DF.anc A (v x) (v y)) :
    Path (whole d L) x y := by
  have q := a.descend k
  have aux {i} (t : Path (DF.child A) (v x) i) : ∃ z, Path (whole d L) x z ∧ v z = i := by
    induction t with
    | nil => exact ⟨_,.nil,rfl⟩
    | step _ m ih =>
      obtain ⟨z,p,rfl⟩ := ih
      obtain ⟨b,h,u⟩ := c.right (a.parent_edge m).2.2
      exact ⟨b,p.step h,u⟩
  obtain ⟨z,p,t⟩ := aux q
  exact c.one t ▸ p

end Image

end Reach.Cotree
