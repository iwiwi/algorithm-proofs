module
public import Reach.PageObservation

@[expose] public section

/-! Exactly the inspected pages and header suffice to determine the writes. Every other stored word is retained. -/
namespace Reach.Snapshot
open Packed Wagner _root_.Reach.Sep Paths Rotation Model Cost
variable {n : Nat} {G D : Graph n} {x y : Fin n}
variable {H F : List (Op n)} {o : Op n} {L U K W : List (Key n)}

namespace State
variable {S T : State n}

theorem local_write (s : S.ok) (t : T.ok) (h : seen S T [.head])
    (d : seen S T (S.look o)) (k : seen S T (S.fetch o))
    (m : ¬S.rebuild o) (a : o.kind ≠ .ask) : seen (S.next o) (T.next o) (S.patch o) := by
  have p := known_routes s t h d
  have v := known_observations h k
  obtain ⟨u,g⟩ := read_head h
  have b : ¬T.rebuild o := mt (rebuild_iff u).mpr m
  rw [patch,ite_eq_right m,fetch,ite_eq_right m,next,next,ite_eq_right a,ite_eq_right a,ite_eq_right m,ite_eq_right b]
  intro x w
  rcases List.mem_cons.mp w with rfl|w
  · simp only [page,u,g]
  obtain ⟨i,jw,rfl⟩ := List.mem_map.mp w
  obtain ⟨e,j⟩ := repair_mem.mp jw
  obtain ⟨_,_,_,_,s,_⟩ := s
  obtain ⟨_,_,_,_,t,_⟩ := t
  have z := repair_eq s t p v j e
  simp only [page,←u,z]

theorem writes_known (s : S.ok) (t : T.ok) (h : seen S T [.head])
    (d : seen S T (S.look o)) (k : seen S T (S.fetch o)) :
    seen (S.next o) (T.next o) (S.patch o) := by
  by_cases y : S.rebuild o
  · rw [whole h y k]; exact fun _ _ => rfl
  by_cases a : o.kind = .ask
  · rw [next,next,ite_eq_left a,ite_eq_left a,patch,ite_eq_right y]
    intro i m
    rcases List.mem_cons.mp m with rfl|m
    · exact h _ (.head _)
    exact k _ m
  exact local_write s t h d k y a

theorem kept (s : S.ok) {j : Slot} (p : j ∈ places n) (m : j ∉ S.patch o) :
    (S.next o).page j = S.page j := by
  by_cases b : S.rebuild o
  · rw [patch,ite_eq_left b] at m; exact (m p).elim
  by_cases a : o.kind = .ask
  · rw [next,ite_eq_left a]
  rw [next,ite_eq_right a,ite_eq_right b]
  rw [patch,ite_eq_right b,fetch,ite_eq_right b] at m
  cases j with
  | head => exact (m (.head _)).elim
  | group i => rfl
  | cell i =>
    have l := cell_mem.mp p
    have t : ¬affected S.order o i :=
      fun g => m (.tail _ (List.mem_map_of_mem (repair_mem.mpr ⟨.inl g,l⟩)))
    obtain ⟨_,_,G,_,h,_⟩ := s
    simp only [page,node_fixed h t l]

noncomputable def visits (S : State n) (o : Op n) :=
  open Classical in 1 + (buckets (index S.order) o).length +
    (S.fetch o).length + (S.patch o).length

theorem visit_bound (S : State n) (o : Op n) :
    S.visits o ≤ 5 + 18*(tall n+1) + (open Classical in if S.rebuild o then 46*radius n else 0) := by
  unfold visits patch fetch
  have w := repair_size S.order o
  simp only [buckets,route,List.length_map,List.length_cons,List.length_nil]
  split <;> simp only [places_length,List.length_cons,List.length_map] <;> omega

end State

end Reach.Snapshot
