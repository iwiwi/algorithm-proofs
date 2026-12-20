module

public import Interval.CensusPages

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Census

macro "census_step" : tactic => `(tactic| (
  try dsimp only
  repeat' split
  all_goals first
    | exact same _
    | (simp only [head,request,frame,result,View.plus,blank,List.cons_append,
          List.nil_append]
       apply share
       simp only [rows,List.flatMap_cons,List.flatMap_nil,spatial,List.subset_def,
         List.mem_append,List.mem_cons,List.not_mem_nil]
       grind)
))

theorem op_append_move (xs : Jobs τ) (ys : Jobs τ) :
    Move (request (τ:=τ) (.append xs ys)) (head (op_append (τ:=τ) xs ys)) 0 := by
  unfold op_append
  repeat' split
  all_goals exact same (blank τ)

theorem op_enumerate_move (h : Heap τ) (n : Nat) (p : Ptr τ) :
    Move (request (τ:=τ) (.enumerate h n p)) (head (op_enumerate (τ:=τ) h n p)) 0 := by
  unfold op_enumerate
  repeat' split
  all_goals exact same (blank τ)

theorem op_partition_move (x : Token τ) (xs : Jobs τ) :
    Move (request (τ:=τ) (.partition x xs)) (head (op_partition (τ:=τ) x xs)) 0 := by
  unfold op_partition
  repeat' split
  all_goals exact same (blank τ)

theorem op_construct_move (w : Params) (z : Fence τ) (t : Tree τ) (h : Heap τ) (xs : Jobs τ) (s : Base τ) :
    Move (request (τ:=τ) (.construct w z t h xs s)) (head (op_construct (τ:=τ) w z t h xs s)) 0 := by
  unfold op_construct
  census_step

theorem op_rejoin_move (w : Params) (z : Fence τ) (x : Token τ) (h : Heap τ) (old : Rgn τ) (s : Base τ) (l : Rgn τ) (r : Rgn τ) (y : Point τ) (size : Nat) :
    Move (request (τ:=τ) (.rejoin w z x h old s l r y size)) (head (op_rejoin (τ:=τ) w z x h old s l r y size)) 0 := by
  unfold op_rejoin
  all_goals exact same (blank τ)

theorem op_revise_move (w : Params) (z : Fence τ) (i : J τ) (t : Tree τ) (h : Heap τ) (u : Rgn τ) (s : Base τ) :
    Move (request (τ:=τ) (.revise w z i t h u s)) (head (op_revise (τ:=τ) w z i t h u s)) 0 := by
  unfold op_revise
  census_step

theorem op_move_move (w : Params) (z : Fence τ) (path : Path) (t : Tree τ) (h : Heap τ) (u : Rgn τ) (s : Base τ) :
    Move (request (τ:=τ) (.move w z path t h u s)) (head (op_move (τ:=τ) w z path t h u s)) 0 := by
  unfold op_move
  census_step

theorem op_sweep_move (g : Heap τ) (t : Tree τ) (h : Heap τ) (u : Rgn τ) (s : Base τ) :
    Move (request (τ:=τ) (.sweep g t h u s)) (head (op_sweep (τ:=τ) g t h u s)) 0 := by
  unfold op_sweep
  census_step

theorem op_owns_move (h : Heap τ) (i : J τ) (t : Tree τ) (p : Ptr τ) :
    Move (request (τ:=τ) (.owns h i t p)) (head (op_owns (τ:=τ) h i t p)) 0 := by
  unfold op_owns
  census_step

theorem op_collect_move (h : Heap τ) (n : Nat) (p : Ptr τ) :
    Move (request (τ:=τ) (.collect h n p)) (head (op_collect (τ:=τ) h n p)) 0 := by
  unfold op_collect
  repeat' split
  all_goals exact same (blank τ)

theorem op_reframe_move (w : Params) (path : Path) (t : Tree τ) (h : Heap τ) (n : Nat) (p : Ptr τ) :
    Move (request (τ:=τ) (.reframe w path t h n p)) (head (op_reframe (τ:=τ) w path t h n p)) 0 := by
  unfold op_reframe
  census_step

theorem op_evacuate_move (t : Tree τ) (g : Heap τ) (h : Heap τ) (n : Nat) (p : Ptr τ) :
    Move (request (τ:=τ) (.evacuate t g h n p)) (head (op_evacuate (τ:=τ) t g h n p)) 0 := by
  unfold op_evacuate
  census_step

theorem op_pop_move (w : Params) (t : Tree τ) (i : J τ) (h : Heap τ) (n : Nat) (p : Ptr τ) :
    Move (request (τ:=τ) (.pop w t i h n p)) (head (op_pop (τ:=τ) w t i h n p)) 0 := by
  unfold op_pop
  census_step

theorem op_push_move (w : Params) (t : Tree τ) (h : Heap τ) (r : Nat) (xs : Jobs τ) (p : Ptr τ) :
    Move (request (τ:=τ) (.push w t h r xs p)) (head (op_push (τ:=τ) w t h r xs p)) 0 := by
  unfold op_push
  census_step

theorem op_carry_move (w : Params) (t : Tree τ) (h : Heap τ) (r : Nat) (xs : Jobs τ) (n : Nat) (p : Ptr τ) :
    Move (request (τ:=τ) (.carry w t h r xs n p)) (head (op_carry (τ:=τ) w t h r xs n p)) 0 := by
  unfold op_carry
  census_step

theorem k_cons_move (i : J τ) (out : Payload τ .jobs) :
    Move ((result (τ:=τ) .jobs out).plus (frame (.cons i))) (head (k_cons (τ:=τ) i out)) 0 := by
  unfold k_cons
  all_goals exact same (blank τ)

theorem k_listedL_move (h : Heap τ) (n : Nat) (p : Ptr τ) (out : Payload τ .jobs) :
    Move ((result (τ:=τ) .jobs out).plus (frame (.listedL h n p))) (head (k_listedL (τ:=τ) h n p out)) 0 := by
  unfold k_listedL
  all_goals exact same (blank τ)

theorem k_listedR_move (xs : Jobs τ) (out : Payload τ .jobs) :
    Move ((result (τ:=τ) .jobs out).plus (frame (.listedR xs))) (head (k_listedR (τ:=τ) xs out)) 0 := by
  unfold k_listedR
  all_goals exact same (blank τ)

theorem k_partition_move (i : J τ) (left : Bool) (out : Payload τ .halves) :
    Move ((result (τ:=τ) .halves out).plus (frame (.partition i left))) (head (k_partition (τ:=τ) i left out)) 0 := by
  unfold k_partition
  repeat' split
  all_goals exact same (blank τ)

theorem k_divide_move (w : Params) (z : Fence τ) (x : Token τ) (l : Tree τ) (r : Tree τ) (h : Heap τ) (s : Base τ) (out : Payload τ .halves) :
    Move ((result (τ:=τ) .halves out).plus (frame (.divide w z x l r h s))) (head (k_divide (τ:=τ) w z x l r h s out)) 0 := by
  unfold k_divide
  census_step

theorem k_madeL_move (w : Params) (z : Fence τ) (x : Token τ) (r : Tree τ) (ys : Jobs τ) (base : Ptr τ) (s : Base τ) (out : Payload τ .region) :
    Move ((result (τ:=τ) .region out).plus (frame (.madeL w z x r ys base s))) (head (k_madeL (τ:=τ) w z x r ys base s out)) 0 := by
  unfold k_madeL
  census_step

theorem k_madeR_move (w : Params) (z : Fence τ) (x : Token τ) (l : Rgn τ) (base : Ptr τ) (d : Nat) (out : Payload τ .region) :
    Move ((result (τ:=τ) .region out).plus (frame (.madeR w z x l base d))) (head (k_madeR (τ:=τ) w z x l base d out)) 0 := by
  unfold k_madeR
  all_goals exact same (blank τ)

theorem k_height_move (w : Params) (z : Fence τ) (x : Token τ) (h : Heap τ) (l : Rgn τ) (r : Rgn τ) (base : Ptr τ) (d : Nat) (out : Payload τ .flag) :
    Move ((result (τ:=τ) .flag out).plus (frame (.height w z x h l r base d))) (head (k_height (τ:=τ) w z x h l r base d out)) 0 := by
  unfold k_height
  all_goals exact same (blank τ)

theorem k_makeNode_move (x : Token τ) (l : Rgn τ) (r : Rgn τ) (d : Nat) (out : Payload τ .table) :
    Move ((result (τ:=τ) .table out).plus (frame (.makeNode x l r d))) (head (k_makeNode (τ:=τ) x l r d out)) 0 := by
  unfold k_makeNode
  all_goals exact same (blank τ)

theorem k_newHeight_move (w : Params) (z : Fence τ) (x : Token τ) (h : Heap τ) (a : Two τ) (base : Ptr τ) (l : Rgn τ) (r : Rgn τ) (y : Point τ) (size : Nat) (out : Payload τ .flag) :
    Move ((result (τ:=τ) .flag out).plus (frame (.newHeight w z x h a base l r y size))) (head (k_newHeight (τ:=τ) w z x h a base l r y size out)) 0 := by
  unfold k_newHeight
  all_goals exact same (blank τ)

theorem k_repaired_move (x : Token τ) (l : Rgn τ) (r : Rgn τ) (y : Point τ) (size : Nat) (out : Payload τ .table) :
    Move ((result (τ:=τ) .table out).plus (frame (.repaired x l r y size))) (head (k_repaired (τ:=τ) x l r y size out)) 0 := by
  unfold k_repaired
  all_goals exact same (blank τ)

theorem k_editL_move (h : Heap τ) (w : Params) (z : Fence τ) (x : Token τ) (old : Rgn τ) (s : Base τ) (right : Rgn τ) (out : Payload τ .revision) :
    Move ((result (τ:=τ) .revision out).plus (frame (.editL h w z x old s right))) (head (k_editL (τ:=τ) h w z x old s right out)) 0 := by
  unfold k_editL
  all_goals exact same (blank τ)

theorem k_editPoint_move (w : Params) (z : Fence τ) (x : Token τ) (h : Heap τ) (old : Rgn τ) (s : Base τ) (l : Rgn τ) (r : Rgn τ) (d : Nat) (out : Payload τ .value) :
    Move ((result (τ:=τ) .value out).plus (frame (.editPoint w z x h old s l r d))) (head (k_editPoint (τ:=τ) w z x h old s l r d out)) 0 := by
  unfold k_editPoint
  all_goals exact same (blank τ)

theorem k_editR_move (w : Params) (z : Fence τ) (x : Token τ) (old : Rgn τ) (s : Base τ) (left : Rgn τ) (out : Payload τ .revision) :
    Move ((result (τ:=τ) .revision out).plus (frame (.editR w z x old s left))) (head (k_editR (τ:=τ) w z x old s left out)) 0 := by
  unfold k_editR
  all_goals exact same (blank τ)

theorem k_rebuild_move (w : Params) (z : Fence τ) (t : Tree τ) (h : Heap τ) (s : Base τ) (out : Payload τ .jobs) :
    Move ((result (τ:=τ) .jobs out).plus (frame (.rebuild w z t h s))) (head (k_rebuild (τ:=τ) w z t h s out)) 0 := by
  unfold k_rebuild
  census_step

theorem k_moveL_move (x : Token τ) (old : Two τ) (right : Rgn τ) (out : Payload τ .region) :
    Move ((result (τ:=τ) .region out).plus (frame (.moveL x old right))) (head (k_moveL (τ:=τ) x old right out)) 0 := by
  unfold k_moveL
  all_goals exact same (blank τ)

theorem k_moveR_move (x : Token τ) (old : Two τ) (left : Rgn τ) (out : Payload τ .region) :
    Move ((result (τ:=τ) .region out).plus (frame (.moveR x old left))) (head (k_moveR (τ:=τ) x old left out)) 0 := by
  unfold k_moveR
  all_goals exact same (blank τ)

theorem k_sweepL_move (g : Heap τ) (x : Token τ) (r : Tree τ) (old : Two τ) (rest : Rgn τ) (base : Ptr τ) (s : Base τ) (out : Payload τ .region) :
    Move ((result (τ:=τ) .region out).plus (frame (.sweepL g x r old rest base s))) (head (k_sweepL (τ:=τ) g x r old rest base s out)) 0 := by
  unfold k_sweepL
  census_step

theorem k_sweepR_move (g : Heap τ) (x : Token τ) (old : Two τ) (base : Ptr τ) (left : Rgn τ) (d : Nat) (out : Payload τ .region) :
    Move ((result (τ:=τ) .region out).plus (frame (.sweepR g x old base left d))) (head (k_sweepR (τ:=τ) g x old base left d out)) 0 := by
  unfold k_sweepR
  all_goals exact same (blank τ)

theorem k_collected_move (h : Heap τ) (n : Nat) (p : Ptr τ) (out : Payload τ .jobs) :
    Move ((result (τ:=τ) .jobs out).plus (frame (.collected h n p))) (head (k_collected (τ:=τ) h n p out)) 0 := by
  unfold k_collected
  all_goals exact same (blank τ)

theorem k_reframed_move (w : Params) (path : Path) (t : Tree τ) (rank : Nat) (old : Rgn τ) (out : Payload τ .stack) :
    Move ((result (τ:=τ) .stack out).plus (frame (.reframed w path t rank old))) (head (k_reframed (τ:=τ) w path t rank old out)) 0 := by
  unfold k_reframed
  census_step

theorem k_saved_move (rank : Nat) (p : Ptr τ) (d : Nat) (out : Payload τ .region) :
    Move ((result (τ:=τ) .region out).plus (frame (.saved rank p d))) (head (k_saved (τ:=τ) rank p d out)) 0 := by
  unfold k_saved
  all_goals exact same (blank τ)

theorem k_evacuated_move (g : Heap τ) (t : Tree τ) (rank : Nat) (old : Rgn τ) (out : Payload τ .stack) :
    Move ((result (τ:=τ) .stack out).plus (frame (.evacuated g t rank old))) (head (k_evacuated (τ:=τ) g t rank old out)) 0 := by
  unfold k_evacuated
  census_step

theorem k_found_move (w : Params) (t : Tree τ) (i : J τ) (h : Heap τ) (n : Nat) (p : Ptr τ) (rank : Nat) (old : Rgn τ) (out : Payload τ .flag) :
    Move ((result (τ:=τ) .flag out).plus (frame (.found w t i h n p rank old))) (head (k_found (τ:=τ) w t i h n p rank old out)) 0 := by
  unfold k_found
  census_step

theorem k_popped_move (w : Params) (t : Tree τ) (i : J τ) (rank : Nat) (old : Rgn τ) (out : Payload τ .stack) :
    Move ((result (τ:=τ) .stack out).plus (frame (.popped w t i rank old))) (head (k_popped (τ:=τ) w t i rank old out)) 0 := by
  unfold k_popped
  census_step

theorem k_updated_move (rank : Nat) (p : Ptr τ) (d : Nat) (out : Payload τ .revision) :
    Move ((result (τ:=τ) .revision out).plus (frame (.updated rank p d))) (head (k_updated (τ:=τ) rank p d out)) 0 := by
  unfold k_updated
  all_goals exact same (blank τ)

theorem k_carryJobs_move (w : Params) (t : Tree τ) (h : Heap τ) (r : Nat) (xs : Jobs τ) (n : Nat) (p : Ptr τ) (out : Payload τ .jobs) :
    Move ((result (τ:=τ) .jobs out).plus (frame (.carryJobs w t h r xs n p))) (head (k_carryJobs (τ:=τ) w t h r xs n p out)) 0 := by
  unfold k_carryJobs
  census_step

theorem k_carryNext_move (w : Params) (t : Tree τ) (h : Heap τ) (r : Nat) (n : Nat) (p : Ptr τ) (out : Payload τ .jobs) :
    Move ((result (τ:=τ) .jobs out).plus (frame (.carryNext w t h r n p))) (head (k_carryNext (τ:=τ) w t h r n p out)) 0 := by
  unfold k_carryNext
  census_step


end Census
end Engine
end Interval.Live
