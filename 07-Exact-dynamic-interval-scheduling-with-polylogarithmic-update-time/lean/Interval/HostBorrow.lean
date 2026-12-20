module

public import Interval.HostSearch

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Host

theorem op_append_ok (xs : Jobs τ) (ys : Jobs τ) :
    Starts (τ:=τ) (.append xs ys) := by
  apply openReq
  rw [dispatch]
  unfold op_append
  repeat' split
  host_flat

theorem op_enumerate_ok (h : Heap τ) (n : Nat) (p : Ptr τ) :
    Starts (τ:=τ) (.enumerate h n p) := by
  apply openReq
  rw [dispatch]
  unfold op_enumerate
  repeat' split
  host_flat

theorem op_partition_ok (x : Token τ) (xs : Jobs τ) :
    Starts (τ:=τ) (.partition x xs) := by
  apply openReq
  rw [dispatch]
  unfold op_partition
  repeat' split
  host_flat

theorem op_construct_ok (w : Params) (z : Fence τ) (t : Tree τ) (h : Heap τ) (xs : Jobs τ) (s : Base τ) :
    Starts (τ:=τ) (.construct w z t h xs s) := by
  apply openReq
  rw [dispatch]
  unfold op_construct
  repeat' split
  host_flat

theorem op_rejoin_ok (w : Params) (z : Fence τ) (x : Token τ) (h : Heap τ) (old : Rgn τ) (s : Base τ) (l : Rgn τ) (r : Rgn τ) (y : Point τ) (size : Nat) :
    Starts (τ:=τ) (.rejoin w z x h old s l r y size) := by
  apply openReq
  rw [dispatch]
  unfold op_rejoin
  host_flat

theorem op_revise_ok (w : Params) (z : Fence τ) (i : J τ) (t : Tree τ) (h : Heap τ) (u : Rgn τ) (s : Base τ) :
    Starts (τ:=τ) (.revise w z i t h u s) := by
  apply openReq
  rw [dispatch]
  unfold op_revise
  repeat' split
  host_flat

theorem op_move_ok (w : Params) (z : Fence τ) (path : Path) (t : Tree τ) (h : Heap τ) (u : Rgn τ) (s : Base τ) :
    Starts (τ:=τ) (.move w z path t h u s) := by
  apply openReq
  rw [dispatch]
  unfold op_move
  repeat' split
  host_flat

theorem op_sweep_ok (g : Heap τ) (t : Tree τ) (h : Heap τ) (u : Rgn τ) (s : Base τ) :
    Starts (τ:=τ) (.sweep g t h u s) := by
  apply openReq
  rw [dispatch]
  unfold op_sweep
  repeat' split
  host_flat

theorem op_owns_ok (h : Heap τ) (i : J τ) (t : Tree τ) (p : Ptr τ) :
    Starts (τ:=τ) (.owns h i t p) := by
  apply openReq
  rw [dispatch]
  unfold op_owns
  repeat' split
  host_flat

theorem op_collect_ok (h : Heap τ) (n : Nat) (p : Ptr τ) :
    Starts (τ:=τ) (.collect h n p) := by
  apply openReq
  rw [dispatch]
  unfold op_collect
  repeat' split
  host_flat

theorem op_reframe_ok (w : Params) (path : Path) (t : Tree τ) (h : Heap τ) (n : Nat) (p : Ptr τ) :
    Starts (τ:=τ) (.reframe w path t h n p) := by
  apply openReq
  rw [dispatch]
  unfold op_reframe
  repeat' split
  host_flat

theorem op_evacuate_ok (t : Tree τ) (g : Heap τ) (h : Heap τ) (n : Nat) (p : Ptr τ) :
    Starts (τ:=τ) (.evacuate t g h n p) := by
  apply openReq
  rw [dispatch]
  unfold op_evacuate
  repeat' split
  host_flat

theorem op_pop_ok (w : Params) (t : Tree τ) (i : J τ) (h : Heap τ) (n : Nat) (p : Ptr τ) :
    Starts (τ:=τ) (.pop w t i h n p) := by
  apply openReq
  rw [dispatch]
  unfold op_pop
  repeat' split
  host_flat

theorem op_push_ok (w : Params) (t : Tree τ) (h : Heap τ) (r : Nat) (xs : Jobs τ) (p : Ptr τ) :
    Starts (τ:=τ) (.push w t h r xs p) := by
  apply openReq
  rw [dispatch]
  unfold op_push
  host_flat

theorem op_carry_ok (w : Params) (t : Tree τ) (h : Heap τ) (r : Nat) (xs : Jobs τ) (n : Nat) (p : Ptr τ) :
    Starts (τ:=τ) (.carry w t h r xs n p) := by
  apply openReq
  rw [dispatch]
  unfold op_carry
  repeat' split
  host_flat

theorem k_cons_ok (i : J τ) (out : Payload τ .jobs) :
    Returns (τ:=τ) (.cons i) out := by
  apply resumeAt
  rw [resume]
  unfold k_cons
  host_flat

theorem k_listedL_ok (h : Heap τ) (n : Nat) (p : Ptr τ) (out : Payload τ .jobs) :
    Returns (τ:=τ) (.listedL h n p) out := by
  apply resumeAt
  rw [resume]
  unfold k_listedL
  host_flat

theorem k_listedR_ok (xs : Jobs τ) (out : Payload τ .jobs) :
    Returns (τ:=τ) (.listedR xs) out := by
  apply resumeAt
  rw [resume]
  unfold k_listedR
  host_flat

theorem k_partition_ok (i : J τ) (left : Bool) (out : Payload τ .halves) :
    Returns (τ:=τ) (.partition i left) out := by
  apply resumeAt
  rw [resume]
  unfold k_partition
  repeat' split
  host_flat

theorem k_divide_ok (w : Params) (z : Fence τ) (x : Token τ) (l : Tree τ) (r : Tree τ) (h : Heap τ) (s : Base τ) (out : Payload τ .halves) :
    Returns (τ:=τ) (.divide w z x l r h s) out := by
  apply resumeAt
  rw [resume]
  unfold k_divide
  host_flat

theorem k_madeL_ok (w : Params) (z : Fence τ) (x : Token τ) (r : Tree τ) (ys : Jobs τ) (base : Ptr τ) (s : Base τ) (out : Payload τ .region) :
    Returns (τ:=τ) (.madeL w z x r ys base s) out := by
  apply resumeAt
  rw [resume]
  unfold k_madeL
  host_flat

theorem k_madeR_ok (w : Params) (z : Fence τ) (x : Token τ) (l : Rgn τ) (base : Ptr τ) (d : Nat) (out : Payload τ .region) :
    Returns (τ:=τ) (.madeR w z x l base d) out := by
  apply resumeAt
  rw [resume]
  unfold k_madeR
  host_flat

theorem k_height_ok (w : Params) (z : Fence τ) (x : Token τ) (h : Heap τ) (l : Rgn τ) (r : Rgn τ) (base : Ptr τ) (d : Nat) (out : Payload τ .flag) :
    Returns (τ:=τ) (.height w z x h l r base d) out := by
  apply resumeAt
  rw [resume]
  unfold k_height
  host_flat

theorem k_makeNode_ok (x : Token τ) (l : Rgn τ) (r : Rgn τ) (d : Nat) (out : Payload τ .table) :
    Returns (τ:=τ) (.makeNode x l r d) out := by
  apply resumeAt
  rw [resume]
  unfold k_makeNode
  host_flat

theorem k_newHeight_ok (w : Params) (z : Fence τ) (x : Token τ) (h : Heap τ) (a : Two τ) (base : Ptr τ) (l : Rgn τ) (r : Rgn τ) (y : Point τ) (size : Nat) (out : Payload τ .flag) :
    Returns (τ:=τ) (.newHeight w z x h a base l r y size) out := by
  apply resumeAt
  rw [resume]
  unfold k_newHeight
  host_flat

theorem k_repaired_ok (x : Token τ) (l : Rgn τ) (r : Rgn τ) (y : Point τ) (size : Nat) (out : Payload τ .table) :
    Returns (τ:=τ) (.repaired x l r y size) out := by
  apply resumeAt
  rw [resume]
  unfold k_repaired
  host_flat

theorem k_editL_ok (h : Heap τ) (w : Params) (z : Fence τ) (x : Token τ) (old : Rgn τ) (s : Base τ) (right : Rgn τ) (out : Payload τ .revision) :
    Returns (τ:=τ) (.editL h w z x old s right) out := by
  apply resumeAt
  rw [resume]
  unfold k_editL
  host_flat

theorem k_editPoint_ok (w : Params) (z : Fence τ) (x : Token τ) (h : Heap τ) (old : Rgn τ) (s : Base τ) (l : Rgn τ) (r : Rgn τ) (d : Nat) (out : Payload τ .value) :
    Returns (τ:=τ) (.editPoint w z x h old s l r d) out := by
  apply resumeAt
  rw [resume]
  unfold k_editPoint
  host_flat

theorem k_editR_ok (w : Params) (z : Fence τ) (x : Token τ) (old : Rgn τ) (s : Base τ) (left : Rgn τ) (out : Payload τ .revision) :
    Returns (τ:=τ) (.editR w z x old s left) out := by
  apply resumeAt
  rw [resume]
  unfold k_editR
  host_flat

theorem k_rebuild_ok (w : Params) (z : Fence τ) (t : Tree τ) (h : Heap τ) (s : Base τ) (out : Payload τ .jobs) :
    Returns (τ:=τ) (.rebuild w z t h s) out := by
  apply resumeAt
  rw [resume]
  unfold k_rebuild
  host_flat

theorem k_moveL_ok (x : Token τ) (old : Two τ) (right : Rgn τ) (out : Payload τ .region) :
    Returns (τ:=τ) (.moveL x old right) out := by
  apply resumeAt
  rw [resume]
  unfold k_moveL
  host_flat

theorem k_moveR_ok (x : Token τ) (old : Two τ) (left : Rgn τ) (out : Payload τ .region) :
    Returns (τ:=τ) (.moveR x old left) out := by
  apply resumeAt
  rw [resume]
  unfold k_moveR
  host_flat

theorem k_sweepL_ok (g : Heap τ) (x : Token τ) (r : Tree τ) (old : Two τ) (rest : Rgn τ) (base : Ptr τ) (s : Base τ) (out : Payload τ .region) :
    Returns (τ:=τ) (.sweepL g x r old rest base s) out := by
  apply resumeAt
  rw [resume]
  unfold k_sweepL
  host_flat

theorem k_sweepR_ok (g : Heap τ) (x : Token τ) (old : Two τ) (base : Ptr τ) (left : Rgn τ) (d : Nat) (out : Payload τ .region) :
    Returns (τ:=τ) (.sweepR g x old base left d) out := by
  apply resumeAt
  rw [resume]
  unfold k_sweepR
  host_flat

theorem k_collected_ok (h : Heap τ) (n : Nat) (p : Ptr τ) (out : Payload τ .jobs) :
    Returns (τ:=τ) (.collected h n p) out := by
  apply resumeAt
  rw [resume]
  unfold k_collected
  host_flat

theorem k_reframed_ok (w : Params) (path : Path) (t : Tree τ) (rank : Nat) (old : Rgn τ) (out : Payload τ .stack) :
    Returns (τ:=τ) (.reframed w path t rank old) out := by
  apply resumeAt
  rw [resume]
  unfold k_reframed
  host_flat

theorem k_saved_ok (rank : Nat) (p : Ptr τ) (d : Nat) (out : Payload τ .region) :
    Returns (τ:=τ) (.saved rank p d) out := by
  apply resumeAt
  rw [resume]
  unfold k_saved
  host_flat

theorem k_evacuated_ok (g : Heap τ) (t : Tree τ) (rank : Nat) (old : Rgn τ) (out : Payload τ .stack) :
    Returns (τ:=τ) (.evacuated g t rank old) out := by
  apply resumeAt
  rw [resume]
  unfold k_evacuated
  host_flat

theorem k_found_ok (w : Params) (t : Tree τ) (i : J τ) (h : Heap τ) (n : Nat) (p : Ptr τ) (rank : Nat) (old : Rgn τ) (out : Payload τ .flag) :
    Returns (τ:=τ) (.found w t i h n p rank old) out := by
  apply resumeAt
  rw [resume]
  unfold k_found
  repeat' split
  host_flat

theorem k_popped_ok (w : Params) (t : Tree τ) (i : J τ) (rank : Nat) (old : Rgn τ) (out : Payload τ .stack) :
    Returns (τ:=τ) (.popped w t i rank old) out := by
  apply resumeAt
  rw [resume]
  unfold k_popped
  host_flat

theorem k_updated_ok (rank : Nat) (p : Ptr τ) (d : Nat) (out : Payload τ .revision) :
    Returns (τ:=τ) (.updated rank p d) out := by
  apply resumeAt
  rw [resume]
  unfold k_updated
  host_flat

theorem k_carryJobs_ok (w : Params) (t : Tree τ) (h : Heap τ) (r : Nat) (xs : Jobs τ) (n : Nat) (p : Ptr τ) (out : Payload τ .jobs) :
    Returns (τ:=τ) (.carryJobs w t h r xs n p) out := by
  apply resumeAt
  rw [resume]
  unfold k_carryJobs
  host_flat

theorem k_carryNext_ok (w : Params) (t : Tree τ) (h : Heap τ) (r : Nat) (n : Nat) (p : Ptr τ) (out : Payload τ .jobs) :
    Returns (τ:=τ) (.carryNext w t h r n p) out := by
  apply resumeAt
  rw [resume]
  unfold k_carryNext
  host_flat

end Host
end Engine
end Interval.Live
