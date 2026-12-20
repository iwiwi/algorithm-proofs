module

public import Interval.CounterRegion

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

theorem op_owns_ok (h : Heap τ) (i : J τ) (t : Tree τ) (p : Ptr τ) :
    Start (τ:=τ) (.owns h i t p) := by
  unfold Start
  rw [dispatch]
  unfold op_owns
  repeat' split
  counter_close

theorem op_collect_ok (h : Heap τ) (n : Nat) (p : Ptr τ) :
    Start (τ:=τ) (.collect h n p) := by
  unfold Start
  rw [dispatch]
  unfold op_collect
  repeat' split
  counter_close

theorem op_reframe_ok (w : Params) (path : Path) (t : Tree τ) (h : Heap τ) (n : Nat) (p : Ptr τ) :
    Start (τ:=τ) (.reframe w path t h n p) := by
  unfold Start
  rw [dispatch]
  unfold op_reframe
  repeat' split
  counter_close

theorem op_evacuate_ok (t : Tree τ) (g : Heap τ) (h : Heap τ) (n : Nat) (p : Ptr τ) :
    Start (τ:=τ) (.evacuate t g h n p) := by
  unfold Start
  rw [dispatch]
  unfold op_evacuate
  repeat' split
  counter_close

theorem op_pop_ok (w : Params) (t : Tree τ) (i : J τ) (h : Heap τ) (n : Nat) (p : Ptr τ) :
    Start (τ:=τ) (.pop w t i h n p) := by
  unfold Start
  rw [dispatch]
  unfold op_pop
  repeat' split
  counter_close

theorem op_push_ok (w : Params) (t : Tree τ) (h : Heap τ) (r : Nat) (xs : Jobs τ) (p : Ptr τ) :
    Start (τ:=τ) (.push w t h r xs p) := by
  unfold Start
  rw [dispatch]
  unfold op_push
  counter_close

theorem op_carry_ok (w : Params) (t : Tree τ) (h : Heap τ) (r : Nat) (xs : Jobs τ) (n : Nat) (p : Ptr τ) :
    Start (τ:=τ) (.carry w t h r xs n p) := by
  unfold Start
  rw [dispatch]
  unfold op_carry
  repeat' split
  counter_close

theorem k_collected_ok (h : Heap τ) (n : Nat) (p : Ptr τ) (out : Payload τ .jobs) :
    Finish (τ:=τ) (.collected h n p) out := by
  unfold Finish
  rw [resume]
  unfold k_collected
  counter_close

theorem k_reframed_ok (w : Params) (path : Path) (t : Tree τ) (rank : Nat) (old : Rgn τ) (out : Payload τ .stack) :
    Finish (τ:=τ) (.reframed w path t rank old) out := by
  unfold Finish
  rw [resume]
  unfold k_reframed
  counter_close

theorem k_saved_ok (rank : Nat) (p : Ptr τ) (d : Nat) (out : Payload τ .region) :
    Finish (τ:=τ) (.saved rank p d) out := by
  unfold Finish
  rw [resume]
  unfold k_saved
  counter_close

theorem k_evacuated_ok (g : Heap τ) (t : Tree τ) (rank : Nat) (old : Rgn τ) (out : Payload τ .stack) :
    Finish (τ:=τ) (.evacuated g t rank old) out := by
  unfold Finish
  rw [resume]
  unfold k_evacuated
  counter_close

theorem k_found_ok (w : Params) (t : Tree τ) (i : J τ) (h : Heap τ) (n : Nat) (p : Ptr τ) (rank : Nat) (old : Rgn τ) (out : Payload τ .flag) :
    Finish (τ:=τ) (.found w t i h n p rank old) out := by
  unfold Finish
  rw [resume]
  unfold k_found
  repeat' split
  counter_close

theorem k_popped_ok (w : Params) (t : Tree τ) (i : J τ) (rank : Nat) (old : Rgn τ) (out : Payload τ .stack) :
    Finish (τ:=τ) (.popped w t i rank old) out := by
  unfold Finish
  rw [resume]
  unfold k_popped
  counter_close

theorem k_updated_ok (rank : Nat) (p : Ptr τ) (d : Nat) (out : Payload τ .revision) :
    Finish (τ:=τ) (.updated rank p d) out := by
  unfold Finish
  rw [resume]
  unfold k_updated
  counter_close

theorem k_carryJobs_ok (w : Params) (t : Tree τ) (h : Heap τ) (r : Nat) (xs : Jobs τ) (n : Nat) (p : Ptr τ) (out : Payload τ .jobs) :
    Finish (τ:=τ) (.carryJobs w t h r xs n p) out := by
  unfold Finish
  rw [resume]
  unfold k_carryJobs
  counter_close

theorem k_carryNext_ok (w : Params) (t : Tree τ) (h : Heap τ) (r : Nat) (n : Nat) (p : Ptr τ) (out : Payload τ .jobs) :
    Finish (τ:=τ) (.carryNext w t h r n p) out := by
  unfold Finish
  rw [resume]
  unfold k_carryNext
  counter_close

end Counter
end Registers
end Engine
end Interval.Live
