module

public import Interval.FormatAssemble

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Format

local macro "check_path" : tactic => `(tactic|
  repeat' first
  | exact True.intro
  | exact quiet _ rfl rfl
  | exact tail_call _ rfl
  | exact same
  | exact rest
  | exact And.intro same (Or.inl same)
  | exact And.intro none (Or.inl rest)
  | exact And.intro none (Or.inr same)
  | split
  | dsimp only)

theorem op_append_path (xs : Jobs τ) (ys : Jobs τ) :
    Delivers [] (op_append (τ:=τ) xs ys) := by
  unfold op_append
  check_path

theorem op_enumerate_path (h : Heap τ) (n : Nat) (p : Ptr τ) :
    Delivers [] (op_enumerate (τ:=τ) h n p) := by
  unfold op_enumerate
  check_path

theorem op_partition_path (x : Token τ) (xs : Jobs τ) :
    Delivers [] (op_partition (τ:=τ) x xs) := by
  unfold op_partition
  check_path

theorem op_construct_path (w : Params) (z : Fence τ) (t : Tree τ) (h : Heap τ) (xs : Jobs τ) (s : Base τ) :
    Delivers [] (op_construct (τ:=τ) w z t h xs s) := by
  unfold op_construct
  check_path

theorem op_rejoin_path (w : Params) (z : Fence τ) (x : Token τ) (h : Heap τ) (old : Rgn τ) (s : Base τ) (l : Rgn τ) (r : Rgn τ) (y : Point τ) (size : Nat) :
    Delivers [] (op_rejoin (τ:=τ) w z x h old s l r y size) := by
  unfold op_rejoin
  check_path

theorem op_revise_path (w : Params) (z : Fence τ) (i : J τ) (t : Tree τ) (h : Heap τ) (u : Rgn τ) (s : Base τ) :
    Delivers [] (op_revise (τ:=τ) w z i t h u s) := by
  unfold op_revise
  check_path

theorem op_move_path (w : Params) (z : Fence τ) (path : Path) (t : Tree τ) (h : Heap τ) (u : Rgn τ) (s : Base τ) :
    Delivers path (op_move (τ:=τ) w z path t h u s) := by
  unfold op_move
  check_path

theorem op_sweep_path (g : Heap τ) (t : Tree τ) (h : Heap τ) (u : Rgn τ) (s : Base τ) :
    Delivers [] (op_sweep (τ:=τ) g t h u s) := by
  unfold op_sweep
  check_path

theorem op_owns_path (h : Heap τ) (i : J τ) (t : Tree τ) (p : Ptr τ) :
    Delivers [] (op_owns (τ:=τ) h i t p) := by
  unfold op_owns
  check_path

theorem op_collect_path (h : Heap τ) (n : Nat) (p : Ptr τ) :
    Delivers [] (op_collect (τ:=τ) h n p) := by
  unfold op_collect
  check_path

theorem op_reframe_path (w : Params) (path : Path) (t : Tree τ) (h : Heap τ) (n : Nat) (p : Ptr τ) :
    Delivers path (op_reframe (τ:=τ) w path t h n p) := by
  unfold op_reframe
  check_path

theorem op_evacuate_path (t : Tree τ) (g : Heap τ) (h : Heap τ) (n : Nat) (p : Ptr τ) :
    Delivers [] (op_evacuate (τ:=τ) t g h n p) := by
  unfold op_evacuate
  check_path

theorem op_pop_path (w : Params) (t : Tree τ) (i : J τ) (h : Heap τ) (n : Nat) (p : Ptr τ) :
    Delivers [] (op_pop (τ:=τ) w t i h n p) := by
  unfold op_pop
  check_path

theorem op_push_path (w : Params) (t : Tree τ) (h : Heap τ) (r : Nat) (xs : Jobs τ) (p : Ptr τ) :
    Delivers [] (op_push (τ:=τ) w t h r xs p) := by
  unfold op_push
  check_path

theorem op_carry_path (w : Params) (t : Tree τ) (h : Heap τ) (r : Nat) (xs : Jobs τ) (n : Nat) (p : Ptr τ) :
    Delivers [] (op_carry (τ:=τ) w t h r xs n p) := by
  unfold op_carry
  check_path

theorem op_lookup_path (s : Slots τ) (d : Nat) (k : Nat) :
    Delivers [] (op_lookup (τ:=τ) s d k) := by
  unfold op_lookup
  check_path

theorem op_assign_path (s : Slots τ) (v : Option (J τ)) (d : Nat) (k : Nat) :
    Delivers [] (op_assign (τ:=τ) s v d k) := by
  unfold op_assign
  check_path

theorem op_tabulate_path (w : Params) (xs : Jobs τ) :
    Delivers [] (op_tabulate (τ:=τ) w xs) := by
  unfold op_tabulate
  check_path

theorem op_bisect_path (d : Nat) (xs : Jobs τ) :
    Delivers [] (op_bisect (τ:=τ) d xs) := by
  unfold op_bisect
  check_path

theorem op_weave_path (xs : Jobs τ) (ys : Jobs τ) :
    Delivers [] (op_weave (τ:=τ) xs ys) := by
  unfold op_weave
  check_path

theorem op_sort_path (d : Nat) (xs : Jobs τ) :
    Delivers [] (op_sort (τ:=τ) d xs) := by
  unfold op_sort
  check_path

theorem op_map_path (xs : Jobs τ) :
    Delivers [] (op_map (τ:=τ) xs) := by
  unfold op_map
  check_path

theorem op_split_path (d : Nat) (xs : Toks τ) :
    Delivers [] (op_split (τ:=τ) d xs) := by
  unfold op_split
  check_path

theorem op_select_path (d : Nat) (xs : Toks τ) :
    Delivers [] (op_select (τ:=τ) d xs) := by
  unfold op_select
  check_path

theorem op_flatten_path (t : Tree τ) :
    Delivers [] (op_flatten (τ:=τ) t) := by
  unfold op_flatten
  check_path

theorem op_concat_path (xs : Toks τ) (ys : Toks τ) :
    Delivers [] (op_concat (τ:=τ) xs ys) := by
  unfold op_concat
  check_path

theorem op_inject_path (x : Token τ) (xs : Toks τ) :
    Delivers [] (op_inject (τ:=τ) x xs) := by
  unfold op_inject
  check_path

theorem op_replace_path (t : Tree τ) (x : Token τ) :
    Delivers [] (op_replace (τ:=τ) t x) := by
  unfold op_replace
  check_path

theorem op_insert_path (x : Token τ) (t : Tree τ) :
    Delivers [] (op_insert (τ:=τ) x t) := by
  unfold op_insert
  check_path

theorem op_retire_path (t : Tree τ) (path : Path) :
    Delivers path (op_retire (τ:=τ) t path) := by
  unfold op_retire
  check_path

theorem op_setup_path (w : Params) (xs : Jobs τ) :
    Delivers [] (op_setup (τ:=τ) w xs) := by
  unfold op_setup
  check_path

theorem op_route_path (w : Params) (t : Tree τ) (s : Slots τ) (i : J τ) :
    Delivers [] (op_route (τ:=τ) w t s i) := by
  unfold op_route
  check_path

theorem op_stage_path (w : Params) (h : Heap τ) (s : Ctl τ) (e : Edit τ.T) :
    Delivers [] (op_stage (τ:=τ) w h s e) := by
  unfold op_stage
  check_path

theorem op_build_path (w : Params) (xs : Jobs τ) :
    Delivers [] (op_build (τ:=τ) w xs) := by
  unfold op_build
  check_path

theorem op_reset_path (w : Params) (g : Heap τ) (u : Ctl τ) :
    Delivers [] (op_reset (τ:=τ) w g u) := by
  unfold op_reset
  check_path

theorem op_refresh_path (g : Heap τ) (u : Ctl τ) :
    Delivers [] (op_refresh (τ:=τ) g u) := by
  unfold op_refresh
  check_path

theorem op_width_path (n : Nat) (d : Nat) :
    Delivers [] (op_width (τ:=τ) n d) := by
  unfold op_width
  check_path

theorem op_read_path (h : Heap τ) (p : Ptr τ) :
    Delivers [] (op_read (τ:=τ) h p) := by
  unfold op_read
  check_path

theorem op_init_path (w : Params) (xs : Jobs τ) :
    Delivers [] (op_init (τ:=τ) w xs) := by
  unfold op_init
  check_path

theorem op_edit_path (w : Params) (s : Phys.State τ) (e : Edit τ.T) :
    Delivers [] (op_edit (τ:=τ) w s e) := by
  unfold op_edit
  check_path

theorem op_query_path (s : Phys.State τ) :
    Delivers [] (op_query (τ:=τ) s) := by
  unfold op_query
  check_path

theorem k_cons_path (i : J τ) (arg : Payload τ .jobs) :
    Delivers [] (k_cons (τ:=τ) i arg) := by
  unfold k_cons
  check_path

theorem k_listedL_path (h : Heap τ) (n : Nat) (p : Ptr τ) (arg : Payload τ .jobs) :
    Delivers [] (k_listedL (τ:=τ) h n p arg) := by
  unfold k_listedL
  check_path

theorem k_listedR_path (xs : Jobs τ) (arg : Payload τ .jobs) :
    Delivers [] (k_listedR (τ:=τ) xs arg) := by
  unfold k_listedR
  check_path

theorem k_partition_path (i : J τ) (left : Bool) (arg : Payload τ .halves) :
    Delivers [] (k_partition (τ:=τ) i left arg) := by
  unfold k_partition
  check_path

theorem k_divide_path (w : Params) (z : Fence τ) (x : Token τ) (l : Tree τ) (r : Tree τ) (h : Heap τ) (s : Base τ) (arg : Payload τ .halves) :
    Delivers [] (k_divide (τ:=τ) w z x l r h s arg) := by
  unfold k_divide
  check_path

theorem k_madeL_path (w : Params) (z : Fence τ) (x : Token τ) (r : Tree τ) (ys : Jobs τ) (base : Ptr τ) (s : Base τ) (arg : Payload τ .region) :
    Delivers [] (k_madeL (τ:=τ) w z x r ys base s arg) := by
  unfold k_madeL
  check_path

theorem k_madeR_path (w : Params) (z : Fence τ) (x : Token τ) (l : Rgn τ) (base : Ptr τ) (d : Nat) (arg : Payload τ .region) :
    Delivers [] (k_madeR (τ:=τ) w z x l base d arg) := by
  unfold k_madeR
  check_path

theorem k_height_path (w : Params) (z : Fence τ) (x : Token τ) (h : Heap τ) (l : Rgn τ) (r : Rgn τ) (base : Ptr τ) (d : Nat) (arg : Payload τ .flag) :
    Delivers [] (k_height (τ:=τ) w z x h l r base d arg) := by
  unfold k_height
  check_path

theorem k_makeNode_path (x : Token τ) (l : Rgn τ) (r : Rgn τ) (d : Nat) (arg : Payload τ .table) :
    Delivers [] (k_makeNode (τ:=τ) x l r d arg) := by
  unfold k_makeNode
  check_path

theorem k_newHeight_path (w : Params) (z : Fence τ) (x : Token τ) (h : Heap τ) (a : Two τ) (base : Ptr τ) (l : Rgn τ) (r : Rgn τ) (y : Point τ) (size : Nat) (arg : Payload τ .flag) :
    Delivers [] (k_newHeight (τ:=τ) w z x h a base l r y size arg) := by
  unfold k_newHeight
  check_path

theorem k_repaired_path (x : Token τ) (l : Rgn τ) (r : Rgn τ) (y : Point τ) (size : Nat) (arg : Payload τ .table) :
    Delivers [] (k_repaired (τ:=τ) x l r y size arg) := by
  unfold k_repaired
  check_path

theorem k_editL_path (h : Heap τ) (w : Params) (z : Fence τ) (x : Token τ) (old : Rgn τ) (s : Base τ) (right : Rgn τ) (arg : Payload τ .revision) :
    Delivers [] (k_editL (τ:=τ) h w z x old s right arg) := by
  unfold k_editL
  check_path

theorem k_editPoint_path (w : Params) (z : Fence τ) (x : Token τ) (h : Heap τ) (old : Rgn τ) (s : Base τ) (l : Rgn τ) (r : Rgn τ) (d : Nat) (arg : Payload τ .value) :
    Delivers [] (k_editPoint (τ:=τ) w z x h old s l r d arg) := by
  unfold k_editPoint
  check_path

theorem k_editR_path (w : Params) (z : Fence τ) (x : Token τ) (old : Rgn τ) (s : Base τ) (left : Rgn τ) (arg : Payload τ .revision) :
    Delivers [] (k_editR (τ:=τ) w z x old s left arg) := by
  unfold k_editR
  check_path

theorem k_rebuild_path (w : Params) (z : Fence τ) (t : Tree τ) (h : Heap τ) (s : Base τ) (arg : Payload τ .jobs) :
    Delivers [] (k_rebuild (τ:=τ) w z t h s arg) := by
  unfold k_rebuild
  check_path

theorem k_moveL_path (x : Token τ) (old : Two τ) (right : Rgn τ) (arg : Payload τ .region) :
    Delivers [] (k_moveL (τ:=τ) x old right arg) := by
  unfold k_moveL
  check_path

theorem k_moveR_path (x : Token τ) (old : Two τ) (left : Rgn τ) (arg : Payload τ .region) :
    Delivers [] (k_moveR (τ:=τ) x old left arg) := by
  unfold k_moveR
  check_path

theorem k_sweepL_path (g : Heap τ) (x : Token τ) (r : Tree τ) (old : Two τ) (rest : Rgn τ) (base : Ptr τ) (s : Base τ) (arg : Payload τ .region) :
    Delivers [] (k_sweepL (τ:=τ) g x r old rest base s arg) := by
  unfold k_sweepL
  check_path

theorem k_sweepR_path (g : Heap τ) (x : Token τ) (old : Two τ) (base : Ptr τ) (left : Rgn τ) (d : Nat) (arg : Payload τ .region) :
    Delivers [] (k_sweepR (τ:=τ) g x old base left d arg) := by
  unfold k_sweepR
  check_path

theorem k_collected_path (h : Heap τ) (n : Nat) (p : Ptr τ) (arg : Payload τ .jobs) :
    Delivers [] (k_collected (τ:=τ) h n p arg) := by
  unfold k_collected
  check_path

theorem k_reframed_path (w : Params) (path : Path) (t : Tree τ) (rank : Nat) (old : Rgn τ) (arg : Payload τ .stack) :
    Delivers path (k_reframed (τ:=τ) w path t rank old arg) := by
  unfold k_reframed
  exact ⟨none,Or.inl same⟩

theorem k_saved_path (rank : Nat) (p : Ptr τ) (d : Nat) (arg : Payload τ .region) :
    Delivers [] (k_saved (τ:=τ) rank p d arg) := by
  unfold k_saved
  check_path

theorem k_evacuated_path (g : Heap τ) (t : Tree τ) (rank : Nat) (old : Rgn τ) (arg : Payload τ .stack) :
    Delivers [] (k_evacuated (τ:=τ) g t rank old arg) := by
  unfold k_evacuated
  check_path

theorem k_found_path (w : Params) (t : Tree τ) (i : J τ) (h : Heap τ) (n : Nat) (p : Ptr τ) (rank : Nat) (old : Rgn τ) (arg : Payload τ .flag) :
    Delivers [] (k_found (τ:=τ) w t i h n p rank old arg) := by
  unfold k_found
  check_path

theorem k_popped_path (w : Params) (t : Tree τ) (i : J τ) (rank : Nat) (old : Rgn τ) (arg : Payload τ .stack) :
    Delivers [] (k_popped (τ:=τ) w t i rank old arg) := by
  unfold k_popped
  check_path

theorem k_updated_path (rank : Nat) (p : Ptr τ) (d : Nat) (arg : Payload τ .revision) :
    Delivers [] (k_updated (τ:=τ) rank p d arg) := by
  unfold k_updated
  check_path

theorem k_carryJobs_path (w : Params) (t : Tree τ) (h : Heap τ) (r : Nat) (xs : Jobs τ) (n : Nat) (p : Ptr τ) (arg : Payload τ .jobs) :
    Delivers [] (k_carryJobs (τ:=τ) w t h r xs n p arg) := by
  unfold k_carryJobs
  check_path

theorem k_carryNext_path (w : Params) (t : Tree τ) (h : Heap τ) (r : Nat) (n : Nat) (p : Ptr τ) (arg : Payload τ .jobs) :
    Delivers [] (k_carryNext (τ:=τ) w t h r n p arg) := by
  unfold k_carryNext
  check_path

theorem k_assignL_path (s : Slots τ) (arg : Payload τ .slots) :
    Delivers [] (k_assignL (τ:=τ) s arg) := by
  unfold k_assignL
  check_path

theorem k_assignR_path (s : Slots τ) (arg : Payload τ .slots) :
    Delivers [] (k_assignR (τ:=τ) s arg) := by
  unfold k_assignR
  check_path

theorem k_tabulate_path (w : Params) (i : J τ) (arg : Payload τ .slots) :
    Delivers [] (k_tabulate (τ:=τ) w i arg) := by
  unfold k_tabulate
  check_path

theorem k_bisect_path (i : J τ) (arg : Payload τ .halves) :
    Delivers [] (k_bisect (τ:=τ) i arg) := by
  unfold k_bisect
  check_path

theorem k_cut_path (d : Nat) (arg : Payload τ .halves) :
    Delivers [] (k_cut (τ:=τ) d arg) := by
  unfold k_cut
  check_path

theorem k_sortL_path (d : Nat) (ys : Jobs τ) (arg : Payload τ .jobs) :
    Delivers [] (k_sortL (τ:=τ) d ys arg) := by
  unfold k_sortL
  check_path

theorem k_sortR_path (xs : Jobs τ) (arg : Payload τ .jobs) :
    Delivers [] (k_sortR (τ:=τ) xs arg) := by
  unfold k_sortR
  check_path

theorem k_map_path (x : Token τ) (arg : Payload τ .tokens) :
    Delivers [] (k_map (τ:=τ) x arg) := by
  unfold k_map
  check_path

theorem k_split_path (x : Token τ) (arg : Payload τ .split) :
    Delivers [] (k_split (τ:=τ) x arg) := by
  unfold k_split
  check_path

theorem k_select_path (d : Nat) (arg : Payload τ .split) :
    Delivers [] (k_select (τ:=τ) d arg) := by
  unfold k_select
  check_path

theorem k_selectL_path (d : Nat) (x : Token τ) (ys : Toks τ) (arg : Payload τ .tree) :
    Delivers [] (k_selectL (τ:=τ) d x ys arg) := by
  unfold k_selectL
  check_path

theorem k_selectR_path (x : Token τ) (l : Tree τ) (arg : Payload τ .tree) :
    Delivers [] (k_selectR (τ:=τ) x l arg) := by
  unfold k_selectR
  check_path

theorem k_flatL_path (x : Token τ) (r : Tree τ) (arg : Payload τ .tokens) :
    Delivers [] (k_flatL (τ:=τ) x r arg) := by
  unfold k_flatL
  check_path

theorem k_flatR_path (xs : Toks τ) (x : Token τ) (arg : Payload τ .tokens) :
    Delivers [] (k_flatR (τ:=τ) xs x arg) := by
  unfold k_flatR
  check_path

theorem k_inject_path (x : Token τ) (arg : Payload τ .tokens) :
    Delivers [] (k_inject (τ:=τ) x arg) := by
  unfold k_inject
  check_path

theorem k_replaced_path (arg : Payload τ .tokens) :
    Delivers [] (k_replaced (τ:=τ) arg) := by
  unfold k_replaced
  check_path

theorem k_inserted_path (arg : Payload τ .tree) :
    Delivers [] (k_inserted (τ:=τ) arg) := by
  unfold k_inserted
  check_path

theorem k_insertL_path (y : Token τ) (r : Tree τ) (arg : Payload τ .moved) :
    Delivers [] (k_insertL (τ:=τ) y r arg) := by
  unfold k_insertL
  check_path

theorem k_insertR_path (y : Token τ) (l : Tree τ) (arg : Payload τ .moved) :
    Delivers [] (k_insertR (τ:=τ) y l arg) := by
  unfold k_insertR
  check_path

theorem k_retire_path (r : Tree τ) (arg : Payload τ .number) :
    Delivers [] (k_retire (τ:=τ) r arg) := by
  unfold k_retire
  check_path

theorem k_sorted_path (w : Params) (xs : Jobs τ) (arg : Payload τ .jobs) :
    Delivers [] (k_sorted (τ:=τ) w xs arg) := by
  unfold k_sorted
  check_path

theorem k_keys_path (w : Params) (xs : Jobs τ) (arg : Payload τ .tokens) :
    Delivers [] (k_keys (τ:=τ) w xs arg) := by
  unfold k_keys
  check_path

theorem k_spatial_path (w : Params) (xs : Jobs τ) (arg : Payload τ .tree) :
    Delivers [] (k_spatial (τ:=τ) w xs arg) := by
  unfold k_spatial
  check_path

theorem k_dictionary_path (t : Tree τ) (arg : Payload τ .slots) :
    Delivers [] (k_dictionary (τ:=τ) t arg) := by
  unfold k_dictionary
  check_path

theorem k_insertedAt_path (w : Params) (t : Tree τ) (s : Slots τ) (i : J τ) (arg : Payload τ .moved) :
    Delivers [] (k_insertedAt (τ:=τ) w t s i arg) := by
  unfold k_insertedAt
  check_path

theorem k_retired_path (w : Params) (s : Slots τ) (i : J τ) (t : Tree τ) (path : Path) (arg : Payload τ .number) :
    Delivers [] (k_retired (τ:=τ) w s i t path arg) := by
  unfold k_retired
  check_path

theorem k_assigned_path (t : Tree τ) (path : Path) (arg : Payload τ .slots) :
    Delivers [] (k_assigned (τ:=τ) t path arg) := by
  unfold k_assigned
  check_path

theorem k_routed_path (w : Params) (h : Heap τ) (p : Ptr τ) (i : J τ) (arg : Payload τ .routed) :
    Delivers [] (k_routed (τ:=τ) w h p i arg) := by
  unfold k_routed
  check_path

theorem k_located_path (w : Params) (h : Heap τ) (c : Ctl τ) (arg : Payload τ .item) :
    Delivers [] (k_located (τ:=τ) w h c arg) := by
  unfold k_located
  check_path

theorem k_removed_path (w : Params) (t : Tree τ) (h : Heap τ) (p : Ptr τ) (i : J τ) (arg : Payload τ .slots) :
    Delivers [] (k_removed (τ:=τ) w t h p i arg) := by
  unfold k_removed
  check_path

theorem k_ready_path (w : Params) (t : Tree τ) (s : Slots τ) (xs : Jobs τ) (path : Path) (arg : Payload τ .stack) :
    Delivers [] (k_ready (τ:=τ) w t s xs path arg) := by
  unfold k_ready
  check_path

theorem k_final_path (t : Tree τ) (s : Slots τ) (d : Nat) (arg : Payload τ .stack) :
    Delivers [] (k_final (τ:=τ) t s d arg) := by
  unfold k_final
  check_path

theorem k_setup_path (w : Params) (xs : Jobs τ) (arg : Payload τ .setup) :
    Delivers [] (k_setup (τ:=τ) w xs arg) := by
  unfold k_setup
  check_path

theorem k_opened_path (t : Tree τ) (s : Slots τ) (rank : Nat) (arg : Payload τ .region) :
    Delivers [] (k_opened (τ:=τ) t s rank arg) := by
  unfold k_opened
  check_path

theorem k_reset_path (w : Params) (arg : Payload τ .jobs) :
    Delivers [] (k_reset (τ:=τ) w arg) := by
  unfold k_reset
  check_path

theorem k_refresh_path (t : Tree τ) (s : Slots τ) (arg : Payload τ .stack) :
    Delivers [] (k_refresh (τ:=τ) t s arg) := by
  unfold k_refresh
  check_path

theorem k_width_path (arg : Payload τ .depth) :
    Delivers [] (k_width (τ:=τ) arg) := by
  unfold k_width
  check_path

theorem k_report_path (arg : Payload τ .value) :
    Delivers [] (k_report (τ:=τ) arg) := by
  unfold k_report
  check_path

theorem k_started_path (w : Params) (xs : Jobs τ) (arg : Payload τ .depth) :
    Delivers [] (k_started (τ:=τ) w xs arg) := by
  unfold k_started
  check_path

theorem k_staged_path (w : Params) (s : Phys.State τ) (e : Edit τ.T) (arg : Payload τ .depth) :
    Delivers [] (k_staged (τ:=τ) w s e arg) := by
  unfold k_staged
  check_path

theorem k_start_path (arg : Payload τ .operation) :
    Delivers [] (k_start (τ:=τ) arg) := by
  unfold k_start
  check_path

theorem k_settle_path (w : Params) (age : Nat) (seed : Nat) (delta : Nat) (arg : Payload τ .operation) :
    Delivers [] (k_settle (τ:=τ) w age seed delta arg) := by
  unfold k_settle
  check_path

theorem k_install_path (age : Nat) (dropped : Nat) (mid : Ctl τ) (retired : Bool) (arg : Payload τ .operation) :
    Delivers [] (k_install (τ:=τ) age dropped mid retired arg) := by
  unfold k_install
  check_path

theorem k_finish_path (h : Heap τ) (c : Ctl τ) (age : Nat) (seed : Nat) (delta : Nat) (dropped : Nat) (mid : Ctl τ) (retired : Bool) (arg : Payload τ .number) :
    Delivers [] (k_finish (τ:=τ) h c age seed delta dropped mid retired arg) := by
  unfold k_finish
  check_path


end Format
end Engine
end Interval.Live
