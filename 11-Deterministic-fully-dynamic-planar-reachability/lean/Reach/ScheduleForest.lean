module
public import Reach.ScheduleList

@[expose] public section

/-! Specialize the sorted traversal proof to the actual graph and input list. -/
namespace Reach.DF
open Wagner Flux Tape Alg
variable {A : State} {E L : Wave.Arcs} {r s x y z u v w n : Nat}
  {X V : Type} {a b c : Branch A E} {e f : Back A E}
variable {W : List Nat}
noncomputable section

def Input (E : Wave.Arcs) (W : List Nat) :=
  ∀ x y, Wave.arc E x y → x ∈ W ∧ Wave.arc E y x

def again (A : State) (E : Wave.Arcs) (W : List Nat) :=
  visit (schedule A E) ((start A W).map real)

def survey (E : Wave.Arcs) (W : List Nat) :=
  let z := analyze E W
  (z.1,z.2.1,again z.1 E W)

theorem start_iff (E : Wave.Arcs) (W : List Nat) (x : Nat) :
    x ∈ start (visit E W) W ↔ Root (visit E W) x := by
  simp only [start,List.mem_filter,decide_eq_true_eq]
  exact ⟨fun ⟨h,k⟩ => ⟨seeded _ h,k⟩,fun h => ⟨root_visited rfl h,h.2⟩⟩

namespace Input
variable (d : Input E W)
include d

theorem first : View (visit E W) E := view d

theorem expanded : Expansion (visit E W) E (schedule (visit E W) E) ((start (visit E W) W).map real) :=
  ⟨d.first,d.first.scheduled,by intro x; simp [start_iff]⟩

theorem second : Second (visit E W) E (again (visit E W) E W) (schedule (visit E W) E) :=
  d.expanded.result

theorem sorted : d.second.Sorted := by
  intro a b h l
  have m := d.second.edge b
  rw [←h] at m
  exact d.second.forest.order (d.second.edge a) m l (d.first.requested _) a b rfl rfl

end Input

end

end Reach.DF
