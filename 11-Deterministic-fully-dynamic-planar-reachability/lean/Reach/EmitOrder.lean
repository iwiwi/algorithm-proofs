module
public import Reach.Extents

@[expose] public section

/-! Convert a list of targets to ordered cyclic offsets by
splitting at the pivot. No comparison sorting is required. -/
namespace Reach.Brush
open Contours Signs Same Gap Prune Publish
variable {n i j k p x y z a b d : Nat} {A B : List (Nat × Nat)}
  {H : Rel Nat} {pos : Nat → Nat} {l : List Arc} {v w : List Nat}

def order (p : Nat) (v : List Nat) :=
  v.filter (fun y => decide (p ≤ y)) ++ v.filter (fun y => decide (y < p))

def targets (pos : Nat → Nat) (n p : Nat) (v : List Nat) :=
  (order p v).map (fun y => (offset n p y,pos y))

theorem order_mem : y ∈ order p v ↔ y ∈ v := by
  simp only [order,List.mem_append,List.mem_filter,decide_eq_true_eq]
  by_cases h : y ∈ v <;> simp [h] <;> omega

theorem targets_size (pos : Nat → Nat) (n p : Nat) (v : List Nat) :
    (targets pos n p v).length ≤ 2*v.length := by
  unfold targets order
  rw [List.length_map,List.length_append,Nat.two_mul]
  exact Nat.add_le_add (List.length_filter_le _ _) (List.length_filter_le _ _)

theorem sorted_offsets (pos : Nat → Nat) (p : Nat) (o : Ordered n v) :
    ordered (targets pos n p v) := by
  unfold ordered targets order
  rw [List.pairwise_map]
  apply List.pairwise_append.mpr
  constructor
  · rw [List.pairwise_filter]
    exact o.sorted.imp (fun h u w => by simp only [offset,decide_eq_true_eq] at *; split <;> (try split) <;> omega)
  constructor
  · rw [List.pairwise_filter]
    exact o.sorted.imp (fun h u w => by simp only [offset,decide_eq_true_eq] at *; split <;> (try split) <;> omega)
  intro i m j t
  obtain ⟨u,a⟩ := List.mem_filter.mp m
  have b := (List.mem_filter.mp t).2
  have c := o.valid i u
  dsimp only [offset]
  simp only [decide_eq_true_eq] at a b
  split <;> split <;> omega

theorem hit_targets :
    reaches H (targets pos n p v) x i ↔ ∃ y, y ∈ v ∧ Path H x (pos y) ∧ offset n p y = i := by
  simp only [reaches,targets,List.mem_map,order_mem,Prod.mk.injEq]
  exact ⟨fun ⟨_,⟨y,m,e,h⟩,t⟩ => ⟨y,m,h.symm ▸ t,e⟩,
    fun ⟨y,m,t,e⟩ => ⟨_,⟨_,m,e,rfl⟩,t⟩⟩

end Reach.Brush
