module

public import RangeMode.ConcreteBuild

@[expose] public section

namespace RangeMode.Concrete
open RAM Machine Machine.Cmd Fringe

def checkInstruction (readOnly : Bool) (len : Nat) : Instr → Bool
  | .const d x => decide (d < 64 ∧ x < 128)
  | .binary _ d i j => decide (d < 64 ∧ i < 64 ∧ j < 64)
  | .load d a => decide (d < 64 ∧ a < 64)
  | .store a i => !readOnly && decide (a < 64 ∧ i < 64)
  | .branchLE i j pc => decide (i < 64 ∧ j < 64 ∧ pc < len)
  | .halt => true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem query_code :
    query.cost = 565 ∧ query.program.length = 566 ∧
    query.program.all (checkInstruction true 566) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem build_code :
    build.cost = 620 ∧ build.program.length = 621 ∧
    build.program.all (checkInstruction false 621) = true := by decide +kernel

theorem query_readonly {w : Nat} {s : State} (t : Nat) :
    (run query.program w s t).mem = s.mem := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run]
    dsimp only
    split
    · exact ih
    · rename_i ins h
      have he := List.all_eq_true.mp query_code.2.2 ins (List.mem_of_getElem? h)
      cases ins <;> first | exact ih | simp [checkInstruction] at he

end RangeMode.Concrete
