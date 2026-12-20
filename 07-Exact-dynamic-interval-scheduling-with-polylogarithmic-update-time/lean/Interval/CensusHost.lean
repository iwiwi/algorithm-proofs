module

public import Interval.CensusRegions

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Census

theorem op_tabulate_move (w : Params) (xs : Jobs τ) :
    Move (request (τ:=τ) (.tabulate w xs)) (head (op_tabulate (τ:=τ) w xs)) 0 := by
  cases xs with
  | nil => exact emptySlot
  | cons => exact same (blank τ)

theorem op_bisect_move (d : Nat) (xs : Jobs τ) :
    Move (request (τ:=τ) (.bisect d xs)) (head (op_bisect (τ:=τ) d xs)) 0 := by
  unfold op_bisect
  repeat' split
  all_goals exact same (blank τ)

theorem op_weave_move (xs : Jobs τ) (ys : Jobs τ) :
    Move (request (τ:=τ) (.weave xs ys)) (head (op_weave (τ:=τ) xs ys)) 0 := by
  unfold op_weave
  repeat' split
  all_goals exact same (blank τ)

theorem op_sort_move (d : Nat) (xs : Jobs τ) :
    Move (request (τ:=τ) (.sort d xs)) (head (op_sort (τ:=τ) d xs)) 0 := by
  unfold op_sort
  try dsimp only
  repeat' split
  all_goals exact same (blank τ)

theorem op_map_move (xs : Jobs τ) :
    Move (request (τ:=τ) (.map xs)) (head (op_map (τ:=τ) xs)) 0 := by
  unfold op_map
  repeat' split
  all_goals exact same (blank τ)

theorem op_split_move (d : Nat) (xs : Toks τ) :
    Move (request (τ:=τ) (.split d xs)) (head (op_split (τ:=τ) d xs)) 0 := by
  unfold op_split
  repeat' split
  all_goals exact same (blank τ)

theorem op_select_move (d : Nat) (xs : Toks τ) :
    Move (request (τ:=τ) (.select d xs)) (head (op_select (τ:=τ) d xs)) 0 := by
  unfold op_select
  census_step

theorem op_flatten_move (t : Tree τ) :
    Move (request (τ:=τ) (.flatten t)) (head (op_flatten (τ:=τ) t)) 0 := by
  unfold op_flatten
  census_step

theorem op_concat_move (xs : Toks τ) (ys : Toks τ) :
    Move (request (τ:=τ) (.concat xs ys)) (head (op_concat (τ:=τ) xs ys)) 0 := by
  unfold op_concat
  repeat' split
  all_goals exact same (blank τ)

theorem op_inject_move (x : Token τ) (xs : Toks τ) :
    Move (request (τ:=τ) (.inject x xs)) (head (op_inject (τ:=τ) x xs)) 0 := by
  unfold op_inject
  repeat' split
  all_goals exact same (blank τ)

theorem op_replace_move (t : Tree τ) (x : Token τ) :
    Move (request (τ:=τ) (.replace t x)) (head (op_replace (τ:=τ) t x)) 0 := by
  unfold op_replace
  census_step

theorem op_insert_move (x : Token τ) (t : Tree τ) :
    Move (request (τ:=τ) (.insert x t)) (head (op_insert (τ:=τ) x t)) (Host.tip t) := by
  cases t with
  | empty => exact fork x (List.nil_subset _)
  | node n y l r =>
    rw [op_insert,Host.tip]
    case x_2 => simp
    split <;> split
    · exact same _
    · refine share (xs:=[.node n y l r]) (ys:=[l,r]) (rs:=[]) ?_
      simp [rows,spatial,List.subset_def]
      grind
    · exact same _
    · refine share (xs:=[.node n y l r]) (ys:=[r,l]) (rs:=[]) ?_
      simp [rows,spatial,List.subset_def]
      grind

theorem op_retire_move (t : Tree τ) (path : Path) :
    Move (request (τ:=τ) (.retire t path)) (head (op_retire (τ:=τ) t path)) 0 := by
  unfold op_retire
  census_step

theorem op_setup_move (w : Params) (xs : Jobs τ) :
    Move (request (τ:=τ) (.setup w xs)) (head (op_setup (τ:=τ) w xs)) 0 := by
  unfold op_setup
  all_goals exact same (blank τ)

theorem op_route_move (w : Params) (t : Tree τ) (s : Slots τ) (i : J τ) :
    Move (request (τ:=τ) (.route w t s i)) (head (op_route (τ:=τ) w t s i)) 0 := by
  unfold op_route
  census_step

theorem k_assignL_move (s : Slots τ) (out : Payload τ .slots) :
    Move ((result (τ:=τ) .slots out).plus (frame (.assignL s))) (head (k_assignL (τ:=τ) s out)) 0 := by
  exact assignFinish out s out s (List.Perm.refl _)

theorem k_assignR_move (s : Slots τ) (out : Payload τ .slots) :
    Move ((result (τ:=τ) .slots out).plus (frame (.assignR s))) (head (k_assignR (τ:=τ) s out)) 0 := by
  exact assignFinish out s s out List.perm_append_comm

theorem k_tabulate_move (w : Params) (i : J τ) (out : Payload τ .slots) :
    Move ((result (τ:=τ) .slots out).plus (frame (.tabulate w i))) (head (k_tabulate (τ:=τ) w i out)) 0 := by
  unfold k_tabulate
  census_step

theorem k_bisect_move (i : J τ) (out : Payload τ .halves) :
    Move ((result (τ:=τ) .halves out).plus (frame (.bisect i))) (head (k_bisect (τ:=τ) i out)) 0 := by
  unfold k_bisect
  all_goals exact same (blank τ)

theorem k_cut_move (d : Nat) (out : Payload τ .halves) :
    Move ((result (τ:=τ) .halves out).plus (frame (.cut d))) (head (k_cut (τ:=τ) d out)) 0 := by
  unfold k_cut
  all_goals exact same (blank τ)

theorem k_sortL_move (d : Nat) (ys : Jobs τ) (out : Payload τ .jobs) :
    Move ((result (τ:=τ) .jobs out).plus (frame (.sortL d ys))) (head (k_sortL (τ:=τ) d ys out)) 0 := by
  unfold k_sortL
  all_goals exact same (blank τ)

theorem k_sortR_move (xs : Jobs τ) (out : Payload τ .jobs) :
    Move ((result (τ:=τ) .jobs out).plus (frame (.sortR xs))) (head (k_sortR (τ:=τ) xs out)) 0 := by
  unfold k_sortR
  all_goals exact same (blank τ)

theorem k_map_move (x : Token τ) (out : Payload τ .tokens) :
    Move ((result (τ:=τ) .tokens out).plus (frame (.map x))) (head (k_map (τ:=τ) x out)) 0 := by
  unfold k_map
  all_goals exact same (blank τ)

theorem k_split_move (x : Token τ) (out : Payload τ .split) :
    Move ((result (τ:=τ) .split out).plus (frame (.split x))) (head (k_split (τ:=τ) x out)) 0 := by
  unfold k_split
  all_goals exact same (blank τ)

theorem k_select_move (d : Nat) (out : Payload τ .split) :
    Move ((result (τ:=τ) .split out).plus (frame (.select d))) (head (k_select (τ:=τ) d out)) 0 := by
  unfold k_select
  census_step

theorem k_selectL_move (d : Nat) (x : Token τ) (ys : Toks τ) (out : Payload τ .tree) :
    Move ((result (τ:=τ) .tree out).plus (frame (.selectL d x ys))) (head (k_selectL (τ:=τ) d x ys out)) 0 := by
  unfold k_selectL
  census_step

theorem k_selectR_move (x : Token τ) (l : Tree τ) (out : Payload τ .tree) :
    Move ((result (τ:=τ) .tree out).plus (frame (.selectR x l))) (head (k_selectR (τ:=τ) x l out)) 1 := by
  refine fork (xs:=[out,l]) (rs:=[]) x ?_
  simp [rows,List.subset_def]
  grind

theorem k_flatL_move (x : Token τ) (r : Tree τ) (out : Payload τ .tokens) :
    Move ((result (τ:=τ) .tokens out).plus (frame (.flatL x r))) (head (k_flatL (τ:=τ) x r out)) 0 := by
  unfold k_flatL
  census_step

theorem k_flatR_move (xs : Toks τ) (x : Token τ) (out : Payload τ .tokens) :
    Move ((result (τ:=τ) .tokens out).plus (frame (.flatR xs x))) (head (k_flatR (τ:=τ) xs x out)) 0 := by
  unfold k_flatR
  all_goals exact same (blank τ)

theorem k_inject_move (x : Token τ) (out : Payload τ .tokens) :
    Move ((result (τ:=τ) .tokens out).plus (frame (.inject x))) (head (k_inject (τ:=τ) x out)) 0 := by
  unfold k_inject
  all_goals exact same (blank τ)

theorem k_replaced_move (out : Payload τ .tokens) :
    Move ((result (τ:=τ) .tokens out).plus (frame (.replaced))) (head (k_replaced (τ:=τ) out)) 0 := by
  unfold k_replaced
  all_goals exact same (blank τ)

theorem k_inserted_move (out : Payload τ .tree) :
    Move ((result (τ:=τ) .tree out).plus (frame (.inserted))) (head (k_inserted (τ:=τ) out)) 0 := by
  unfold k_inserted
  census_step

theorem k_insertL_move (y : Token τ) (r : Tree τ) (out : Payload τ .moved) :
    Move ((result (τ:=τ) .moved out).plus (frame (.insertL y r))) (head (k_insertL (τ:=τ) y r out)) 1 := by
  refine fork (xs:=[out.1,r]) (rs:=[]) y ?_
  simp [rows]

theorem k_insertR_move (y : Token τ) (l : Tree τ) (out : Payload τ .moved) :
    Move ((result (τ:=τ) .moved out).plus (frame (.insertR y l))) (head (k_insertR (τ:=τ) y l out)) 1 := by
  refine fork (xs:=[out.1,l]) (rs:=[]) y ?_
  simp [rows,List.subset_def]
  grind

theorem k_retire_move (r : Tree τ) (out : Payload τ .number) :
    Move ((result (τ:=τ) .number out).plus (frame (.retire r))) (head (k_retire (τ:=τ) r out)) 0 := by
  unfold k_retire
  census_step

theorem k_sorted_move (w : Params) (xs : Jobs τ) (out : Payload τ .jobs) :
    Move ((result (τ:=τ) .jobs out).plus (frame (.sorted w xs))) (head (k_sorted (τ:=τ) w xs out)) 0 := by
  unfold k_sorted
  all_goals exact same (blank τ)

theorem k_keys_move (w : Params) (xs : Jobs τ) (out : Payload τ .tokens) :
    Move ((result (τ:=τ) .tokens out).plus (frame (.keys w xs))) (head (k_keys (τ:=τ) w xs out)) 0 := by
  unfold k_keys
  all_goals exact same (blank τ)

theorem k_spatial_move (w : Params) (xs : Jobs τ) (out : Payload τ .tree) :
    Move ((result (τ:=τ) .tree out).plus (frame (.spatial w xs))) (head (k_spatial (τ:=τ) w xs out)) 0 := by
  unfold k_spatial
  census_step

theorem k_dictionary_move (t : Tree τ) (out : Payload τ .slots) :
    Move ((result (τ:=τ) .slots out).plus (frame (.dictionary t))) (head (k_dictionary (τ:=τ) t out)) 0 := by
  unfold k_dictionary
  census_step

theorem k_insertedAt_move (w : Params) (t : Tree τ) (s : Slots τ) (i : J τ) (out : Payload τ .moved) :
    Move ((result (τ:=τ) .moved out).plus (frame (.insertedAt w t s i))) (head (k_insertedAt (τ:=τ) w t s i out)) 0 := by
  unfold k_insertedAt
  census_step

theorem k_retired_move (w : Params) (s : Slots τ) (i : J τ) (t : Tree τ) (path : Path) (out : Payload τ .number) :
    Move ((result (τ:=τ) .number out).plus (frame (.retired w s i t path))) (head (k_retired (τ:=τ) w s i t path out)) 0 := by
  unfold k_retired
  census_step

theorem k_assigned_move (t : Tree τ) (path : Path) (out : Payload τ .slots) :
    Move ((result (τ:=τ) .slots out).plus (frame (.assigned t path))) (head (k_assigned (τ:=τ) t path out)) 0 := by
  unfold k_assigned
  census_step


end Census
end Engine
end Interval.Live
