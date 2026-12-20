module

public import Interval.ScratchBatch

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Scratch

theorem op_append_ok (xs : Jobs τ) (ys : Jobs τ) :
    Start (τ:=τ) (.append xs ys) := by
  unfold Start
  rw [dispatch]
  unfold op_append
  cases xs <;> dsimp only
  all_goals   repeat' split
  scratch_rest

theorem op_enumerate_ok (h : Heap τ) (n : Nat) (p : Ptr τ) :
    Start (τ:=τ) (.enumerate h n p) := by
  unfold Start
  rw [dispatch]
  unfold op_enumerate
  repeat' split
  scratch_rest

theorem op_partition_ok (x : Token τ) (xs : Jobs τ) :
    Start (τ:=τ) (.partition x xs) := by
  unfold Start
  rw [dispatch]
  unfold op_partition
  cases xs <;> dsimp only
  all_goals   repeat' split
  scratch_rest

theorem op_construct_ok (w : Params) (z : Fence τ) (t : Tree τ) (h : Heap τ) (xs : Jobs τ) (s : Base τ) :
    Start (τ:=τ) (.construct w z t h xs s) := by
  unfold Start
  rw [dispatch]
  unfold op_construct
  cases xs <;> dsimp only
  all_goals   repeat' split
  scratch_rest

theorem op_rejoin_ok (w : Params) (z : Fence τ) (x : Token τ) (h : Heap τ) (old : Rgn τ) (s : Base τ) (l : Rgn τ) (r : Rgn τ) (y : Point τ) (size : Nat) :
    Start (τ:=τ) (.rejoin w z x h old s l r y size) := by
  unfold Start
  rw [dispatch]
  unfold op_rejoin
  scratch_rest

theorem op_revise_ok (w : Params) (z : Fence τ) (i : J τ) (t : Tree τ) (h : Heap τ) (u : Rgn τ) (s : Base τ) :
    Start (τ:=τ) (.revise w z i t h u s) := by
  unfold Start
  rw [dispatch]
  unfold op_revise
  repeat' split
  scratch_rest

theorem op_move_ok (w : Params) (z : Fence τ) (path : Path) (t : Tree τ) (h : Heap τ) (u : Rgn τ) (s : Base τ) :
    Start (τ:=τ) (.move w z path t h u s) := by
  unfold Start
  rw [dispatch]
  unfold op_move
  repeat' split
  scratch_rest

theorem op_sweep_ok (g : Heap τ) (t : Tree τ) (h : Heap τ) (u : Rgn τ) (s : Base τ) :
    Start (τ:=τ) (.sweep g t h u s) := by
  unfold Start
  rw [dispatch]
  unfold op_sweep
  repeat' split
  scratch_rest

theorem op_owns_ok (h : Heap τ) (i : J τ) (t : Tree τ) (p : Ptr τ) :
    Start (τ:=τ) (.owns h i t p) := by
  unfold Start
  rw [dispatch]
  unfold op_owns
  repeat' split
  scratch_rest

theorem op_collect_ok (h : Heap τ) (n : Nat) (p : Ptr τ) :
    Start (τ:=τ) (.collect h n p) := by
  unfold Start
  rw [dispatch]
  unfold op_collect
  repeat' split
  scratch_rest

theorem op_reframe_ok (w : Params) (path : Path) (t : Tree τ) (h : Heap τ) (n : Nat) (p : Ptr τ) :
    Start (τ:=τ) (.reframe w path t h n p) := by
  unfold Start
  rw [dispatch]
  unfold op_reframe
  repeat' split
  scratch_rest

theorem op_evacuate_ok (t : Tree τ) (g : Heap τ) (h : Heap τ) (n : Nat) (p : Ptr τ) :
    Start (τ:=τ) (.evacuate t g h n p) := by
  unfold Start
  rw [dispatch]
  unfold op_evacuate
  repeat' split
  scratch_rest

theorem op_pop_ok (w : Params) (t : Tree τ) (i : J τ) (h : Heap τ) (n : Nat) (p : Ptr τ) :
    Start (τ:=τ) (.pop w t i h n p) := by
  unfold Start
  rw [dispatch]
  unfold op_pop
  repeat' split
  scratch_rest

theorem op_push_ok (w : Params) (t : Tree τ) (h : Heap τ) (r : Nat) (xs : Jobs τ) (p : Ptr τ) :
    Start (τ:=τ) (.push w t h r xs p) := by
  unfold Start
  rw [dispatch]
  unfold op_push
  scratch_rest

theorem op_carry_ok (w : Params) (t : Tree τ) (h : Heap τ) (r : Nat) (xs : Jobs τ) (n : Nat) (p : Ptr τ) :
    Start (τ:=τ) (.carry w t h r xs n p) := by
  unfold Start
  rw [dispatch]
  unfold op_carry
  repeat' split
  scratch_rest

theorem k_cons_ok (i : J τ) (out : Payload τ .jobs) :
    Finish (τ:=τ) (.cons i) out := by
  unfold Finish
  rw [resume]
  unfold k_cons
  scratch_rest

theorem k_listedL_ok (h : Heap τ) (n : Nat) (p : Ptr τ) (out : Payload τ .jobs) :
    Finish (τ:=τ) (.listedL h n p) out := by
  unfold Finish
  rw [resume]
  unfold k_listedL
  scratch_rest

theorem k_listedR_ok (xs : Jobs τ) (out : Payload τ .jobs) :
    Finish (τ:=τ) (.listedR xs) out := by
  unfold Finish
  rw [resume]
  unfold k_listedR
  scratch_rest

theorem k_partition_ok (i : J τ) (left : Bool) (out : Payload τ .halves) :
    Finish (τ:=τ) (.partition i left) out := by
  unfold Finish
  rw [resume]
  unfold k_partition
  repeat' split
  scratch_rest

theorem k_divide_ok (w : Params) (z : Fence τ) (x : Token τ) (l : Tree τ) (r : Tree τ) (h : Heap τ) (s : Base τ) (out : Payload τ .halves) :
    Finish (τ:=τ) (.divide w z x l r h s) out := by
  unfold Finish
  rw [resume]
  unfold k_divide
  scratch_rest

theorem k_madeL_ok (w : Params) (z : Fence τ) (x : Token τ) (r : Tree τ) (ys : Jobs τ) (base : Ptr τ) (s : Base τ) (out : Payload τ .region) :
    Finish (τ:=τ) (.madeL w z x r ys base s) out := by
  unfold Finish
  rw [resume]
  unfold k_madeL
  scratch_rest

theorem k_madeR_ok (w : Params) (z : Fence τ) (x : Token τ) (l : Rgn τ) (base : Ptr τ) (d : Nat) (out : Payload τ .region) :
    Finish (τ:=τ) (.madeR w z x l base d) out := by
  unfold Finish
  rw [resume]
  unfold k_madeR
  scratch_rest

theorem k_height_ok (w : Params) (z : Fence τ) (x : Token τ) (h : Heap τ) (l : Rgn τ) (r : Rgn τ) (base : Ptr τ) (d : Nat) (out : Payload τ .flag) :
    Finish (τ:=τ) (.height w z x h l r base d) out := by
  unfold Finish
  rw [resume]
  unfold k_height
  scratch_rest

theorem k_makeNode_ok (x : Token τ) (l : Rgn τ) (r : Rgn τ) (d : Nat) (out : Payload τ .table) :
    Finish (τ:=τ) (.makeNode x l r d) out := by
  unfold Finish
  rw [resume]
  unfold k_makeNode
  scratch_rest

theorem k_newHeight_ok (w : Params) (z : Fence τ) (x : Token τ) (h : Heap τ) (a : Two τ) (base : Ptr τ) (l : Rgn τ) (r : Rgn τ) (y : Point τ) (size : Nat) (out : Payload τ .flag) :
    Finish (τ:=τ) (.newHeight w z x h a base l r y size) out := by
  unfold Finish
  rw [resume]
  unfold k_newHeight
  scratch_rest

theorem k_repaired_ok (x : Token τ) (l : Rgn τ) (r : Rgn τ) (y : Point τ) (size : Nat) (out : Payload τ .table) :
    Finish (τ:=τ) (.repaired x l r y size) out := by
  unfold Finish
  rw [resume]
  unfold k_repaired
  scratch_rest

theorem k_editL_ok (h : Heap τ) (w : Params) (z : Fence τ) (x : Token τ) (old : Rgn τ) (s : Base τ) (right : Rgn τ) (out : Payload τ .revision) :
    Finish (τ:=τ) (.editL h w z x old s right) out := by
  unfold Finish
  rw [resume]
  unfold k_editL
  scratch_rest

theorem k_editPoint_ok (w : Params) (z : Fence τ) (x : Token τ) (h : Heap τ) (old : Rgn τ) (s : Base τ) (l : Rgn τ) (r : Rgn τ) (d : Nat) (out : Payload τ .value) :
    Finish (τ:=τ) (.editPoint w z x h old s l r d) out := by
  unfold Finish
  rw [resume]
  unfold k_editPoint
  scratch_rest

theorem k_editR_ok (w : Params) (z : Fence τ) (x : Token τ) (old : Rgn τ) (s : Base τ) (left : Rgn τ) (out : Payload τ .revision) :
    Finish (τ:=τ) (.editR w z x old s left) out := by
  unfold Finish
  rw [resume]
  unfold k_editR
  scratch_rest

theorem k_rebuild_ok (w : Params) (z : Fence τ) (t : Tree τ) (h : Heap τ) (s : Base τ) (out : Payload τ .jobs) :
    Finish (τ:=τ) (.rebuild w z t h s) out := by
  unfold Finish
  rw [resume]
  unfold k_rebuild
  scratch_rest

theorem k_moveL_ok (x : Token τ) (old : Two τ) (right : Rgn τ) (out : Payload τ .region) :
    Finish (τ:=τ) (.moveL x old right) out := by
  unfold Finish
  rw [resume]
  unfold k_moveL
  scratch_rest

theorem k_moveR_ok (x : Token τ) (old : Two τ) (left : Rgn τ) (out : Payload τ .region) :
    Finish (τ:=τ) (.moveR x old left) out := by
  unfold Finish
  rw [resume]
  unfold k_moveR
  scratch_rest

theorem k_sweepL_ok (g : Heap τ) (x : Token τ) (r : Tree τ) (old : Two τ) (rest : Rgn τ) (base : Ptr τ) (s : Base τ) (out : Payload τ .region) :
    Finish (τ:=τ) (.sweepL g x r old rest base s) out := by
  unfold Finish
  rw [resume]
  unfold k_sweepL
  scratch_rest

theorem k_sweepR_ok (g : Heap τ) (x : Token τ) (old : Two τ) (base : Ptr τ) (left : Rgn τ) (d : Nat) (out : Payload τ .region) :
    Finish (τ:=τ) (.sweepR g x old base left d) out := by
  unfold Finish
  rw [resume]
  unfold k_sweepR
  scratch_rest

theorem k_collected_ok (h : Heap τ) (n : Nat) (p : Ptr τ) (out : Payload τ .jobs) :
    Finish (τ:=τ) (.collected h n p) out := by
  unfold Finish
  rw [resume]
  unfold k_collected
  scratch_rest

theorem k_reframed_ok (w : Params) (path : Path) (t : Tree τ) (rank : Nat) (old : Rgn τ) (out : Payload τ .stack) :
    Finish (τ:=τ) (.reframed w path t rank old) out := by
  unfold Finish
  rw [resume]
  unfold k_reframed
  scratch_rest

theorem k_saved_ok (rank : Nat) (p : Ptr τ) (d : Nat) (out : Payload τ .region) :
    Finish (τ:=τ) (.saved rank p d) out := by
  unfold Finish
  rw [resume]
  unfold k_saved
  scratch_rest

theorem k_evacuated_ok (g : Heap τ) (t : Tree τ) (rank : Nat) (old : Rgn τ) (out : Payload τ .stack) :
    Finish (τ:=τ) (.evacuated g t rank old) out := by
  unfold Finish
  rw [resume]
  unfold k_evacuated
  scratch_rest

theorem k_found_ok (w : Params) (t : Tree τ) (i : J τ) (h : Heap τ) (n : Nat) (p : Ptr τ) (rank : Nat) (old : Rgn τ) (out : Payload τ .flag) :
    Finish (τ:=τ) (.found w t i h n p rank old) out := by
  unfold Finish
  rw [resume]
  unfold k_found
  repeat' split
  scratch_rest

theorem k_popped_ok (w : Params) (t : Tree τ) (i : J τ) (rank : Nat) (old : Rgn τ) (out : Payload τ .stack) :
    Finish (τ:=τ) (.popped w t i rank old) out := by
  unfold Finish
  rw [resume]
  unfold k_popped
  scratch_rest

theorem k_updated_ok (rank : Nat) (p : Ptr τ) (d : Nat) (out : Payload τ .revision) :
    Finish (τ:=τ) (.updated rank p d) out := by
  unfold Finish
  rw [resume]
  unfold k_updated
  scratch_rest

theorem k_carryJobs_ok (w : Params) (t : Tree τ) (h : Heap τ) (r : Nat) (xs : Jobs τ) (n : Nat) (p : Ptr τ) (out : Payload τ .jobs) :
    Finish (τ:=τ) (.carryJobs w t h r xs n p) out := by
  unfold Finish
  rw [resume]
  unfold k_carryJobs
  scratch_rest

theorem k_carryNext_ok (w : Params) (t : Tree τ) (h : Heap τ) (r : Nat) (n : Nat) (p : Ptr τ) (out : Payload τ .jobs) :
    Finish (τ:=τ) (.carryNext w t h r n p) out := by
  unfold Finish
  rw [resume]
  unfold k_carryNext
  scratch_rest

end Scratch
end Engine
end Interval.Live
