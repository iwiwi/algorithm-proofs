module

public import Interval.CounterSearch

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Registers

open Storage (after entry Account Banks Sees Pathway valid)

namespace Counter

theorem op_emit_ok (h : Heap τ) (test : Test τ) (n : Nat) (a : Point τ) (b : Point τ) (rest : Commands τ) :
    Start (τ:=τ) (.emit h test n a b rest) := by
  unfold Start
  rw [dispatch]
  unfold op_emit
  unfold choose
  repeat' split
  counter_close

theorem op_send_ok (h : Heap τ) (a : Point τ) (n : Nat) (p : Ptr τ) (rest : Commands τ) :
    Start (τ:=τ) (.send h a n p rest) := by
  unfold Start
  rw [dispatch]
  unfold op_send
  repeat' split
  counter_close

theorem op_plan_ok (d : Nat) (n : Nat) (xs : Commands τ) :
    Start (τ:=τ) (.plan d n xs) := by
  unfold Start
  rw [dispatch]
  unfold op_plan
  repeat' split
  counter_close

theorem op_compile_ok (h : Heap τ) (s : Sources τ) (copy : Bool) (xs : Batch τ) :
    Start (τ:=τ) (.compile h s copy xs) := by
  unfold Start
  rw [dispatch]
  unfold op_compile
  counter_close

theorem op_repair_ok (h : Heap τ) (w : Params) (x : Point τ) (s : Sources τ) (test : Test τ) (yes : Bool) :
    Start (τ:=τ) (.repair h w x s test yes) := by
  unfold Start
  rw [dispatch]
  unfold op_repair
  repeat' split
  counter_close

theorem op_copy_ok (g : Heap τ) (h : Heap τ) (m : Two τ) (base : Ptr τ) :
    Start (τ:=τ) (.copy g h m base) := by
  unfold Start
  rw [dispatch]
  unfold op_copy
  repeat' split
  counter_close

theorem k_choice_ok (h : Heap τ) (test : Test τ) (n : Nat) (a : Point τ) (b : Point τ) (rest : Commands τ) (out : Payload τ .choice) :
    Finish (τ:=τ) (.choice h test n a b rest) out := by
  unfold Finish
  rw [resume]
  unfold k_choice
  repeat' split
  counter_close

theorem k_emitR_ok (h : Heap τ) (test : Test τ) (n : Nat) (a : Point τ) (k : Point τ) (out : Payload τ .batch) :
    Finish (τ:=τ) (.emitR h test n a k) out := by
  unfold Finish
  rw [resume]
  unfold k_emitR
  counter_close

theorem k_emitL_ok (r : Nat) (out : Payload τ .batch) :
    Finish (τ:=τ) (.emitL r) out := by
  unfold Finish
  rw [resume]
  unfold k_emitL
  counter_close

theorem k_sendR_ok (h : Heap τ) (a : Point τ) (n : Nat) (p : Ptr τ) (out : Payload τ .batch) :
    Finish (τ:=τ) (.sendR h a n p) out := by
  unfold Finish
  rw [resume]
  unfold k_sendR
  counter_close

theorem k_sendL_ok (r : Nat) (d : Nat) (out : Payload τ .batch) :
    Finish (τ:=τ) (.sendL r d) out := by
  unfold Finish
  rw [resume]
  unfold k_sendL
  counter_close

theorem k_planL_ok (d : Nat) (n : Nat) (out : Payload τ .median) :
    Finish (τ:=τ) (.planL d n) out := by
  unfold Finish
  rw [resume]
  unfold k_planL
  counter_close

theorem k_planR_ok (k : Point τ) (l : Plan τ) (d : Nat) (out : Payload τ .median) :
    Finish (τ:=τ) (.planR k l d) out := by
  unfold Finish
  rw [resume]
  unfold k_planR
  counter_close

theorem k_planned_ok (h : Heap τ) (s : Sources τ) (copy : Bool) (time : Nat) (out : Payload τ .median) :
    Finish (τ:=τ) (.planned h s copy time) out := by
  unfold Finish
  rw [resume]
  unfold k_planned
  counter_close

theorem k_compiled_ok (copy : Bool) (time : Nat) (ticks : Nat) (out : Payload τ .panel) :
    Finish (τ:=τ) (.compiled copy time ticks) out := by
  unfold Finish
  rw [resume]
  unfold k_compiled
  try dsimp only
  repeat' split
  counter_close

theorem k_compile_ok (h : Heap τ) (s : Sources τ) (copy : Bool) (out : Payload τ .batch) :
    Finish (τ:=τ) (.compile h s copy) out := by
  unfold Finish
  rw [resume]
  unfold k_compile
  counter_close

end Counter
end Registers
end Engine
end Interval.Live
