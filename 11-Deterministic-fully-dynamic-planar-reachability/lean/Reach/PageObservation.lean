module
public import Reach.BankPages

@[expose] public section

/-! The three read batches are determined by the operation and the observations obtained so far. -/
namespace Reach.Snapshot
open Packed Wagner _root_.Reach.Sep Paths Rotation Model Cost
variable {n : Nat} {G D : Graph n} {x y : Fin n}
variable {H F : List (Op n)} {o : Op n} {L U K W : List (Key n)}

namespace State
variable {S T : State n}

theorem read_head (h : seen S T [.head]) :
    S.history = T.history ∧ index S.order = index T.order := by
  have := h _ (.head _)
  simpa [page] using this

theorem look_eq (h : seen S T [.head]) (o : Op n) : S.look o = T.look o := by
  rw [look,look,(read_head h).2]

theorem known_routes (s : S.ok) (t : T.ok)
    (h : seen S T [.head]) (d : seen S T (S.look o)) :
    sameRoutes S.order T.order o := by
  obtain ⟨_,_,G,a,u,_⟩ := s
  obtain ⟨_,_,D,b,v,_⟩ := t
  apply bucket_routes u a v b (read_head h).2
  intro i m
  have k := d (Slot.group i) (List.mem_map_of_mem m)
  simpa [page] using k

theorem fetch_eq (s : S.ok) (t : T.ok)
    (h : seen S T [.head]) (d : seen S T (S.look o)) : S.fetch o = T.fetch o := by
  have r := known_routes s t h d
  by_cases y : S.rebuild o
  · rw [fetch,fetch,ite_eq_left y,ite_eq_left ((rebuild_iff (read_head h).1).mp y)]
  rw [fetch,fetch,ite_eq_right y,ite_eq_right (mt (rebuild_iff (read_head h).1).mpr y),repair_eq_of_routes r]

theorem patch_eq (s : S.ok) (t : T.ok)
    (h : seen S T [.head]) (d : seen S T (S.look o)) : S.patch o = T.patch o := by
  by_cases y : S.rebuild o
  · rw [patch,patch,ite_eq_left y,ite_eq_left ((rebuild_iff (read_head h).1).mp y)]
  rw [patch,patch,ite_eq_right y,ite_eq_right (mt (rebuild_iff (read_head h).1).mpr y),fetch_eq s t h d]

theorem seen_node {P : List Slot} {i : Address} (h : S.history = T.history)
    (p : seen S T P) (j : Slot.cell i ∈ P) : node S.order S.history i = node T.order S.history i := by
  have k := p _ j
  simpa [page,←h] using k

theorem known_observations (h : seen S T [.head]) (k : seen S T (S.fetch o)) :
    observed S.order T.order S.history o := by
  intro i j w
  apply seen_node (read_head h).1 k
  unfold fetch
  split
  · exact cell_mem.mpr j
  exact List.mem_map_of_mem (repair_mem.mpr ⟨w,j⟩)

theorem whole (h : seen S T [.head]) (y : S.rebuild o) (k : seen S T (S.fetch o)) :
    S=T := by
  rw [fetch,ite_eq_left y] at k
  have f := (read_head h).1
  have u : S.order = T.order :=
    recover (H:=S.history) (fun i j => seen_node f k (cell_mem.mpr j))
  cases S; cases T; simp_all

theorem reply_known (s : S.ok) (t : T.ok) (h : seen S T [.head])
    (d : seen S T (S.look o)) (k : seen S T (S.fetch o)) : S.reply o = T.reply o :=
  reply_eq s t (read_head h).1 (known_routes s t h d) (known_observations h k)

end State

end Reach.Snapshot
