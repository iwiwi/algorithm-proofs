module

public import Interval.ScratchSpatial

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Scratch

theorem op_lookup_ok (s : Slots τ) (d : Nat) (k : Nat) :
    Start (τ:=τ) (.lookup s d k) := by
  unfold Start
  rw [dispatch]
  unfold op_lookup
  repeat' split
  scratch_rest

theorem op_assign_ok (s : Slots τ) (v : Option (J τ)) (d : Nat) (k : Nat) :
    Start (τ:=τ) (.assign s v d k) := by
  unfold Start
  rw [dispatch]
  unfold op_assign
  repeat' split
  scratch_rest

theorem op_tabulate_ok (w : Params) (xs : Jobs τ) :
    Start (τ:=τ) (.tabulate w xs) := by
  unfold Start
  rw [dispatch]
  unfold op_tabulate
  cases xs with
  | nil => exact entry1
  | cons i xs =>
    change Change (1+xs.length.succ) (3*xs.length.succ) 0 (1+xs.length+(1+0))
      (3*xs.length+0)
    constructor <;> omega

theorem op_bisect_ok (d : Nat) (xs : Jobs τ) :
    Start (τ:=τ) (.bisect d xs) := by
  unfold Start
  rw [dispatch]
  unfold op_bisect
  cases d <;> cases xs <;> dsimp only
  scratch_rest

theorem op_weave_ok (xs : Jobs τ) (ys : Jobs τ) :
    Start (τ:=τ) (.weave xs ys) := by
  unfold Start
  rw [dispatch]
  unfold op_weave
  cases xs <;> cases ys <;> dsimp only
  all_goals repeat' split
  scratch_rest

theorem op_sort_ok (d : Nat) (xs : Jobs τ) :
    Start (τ:=τ) (.sort d xs) := by
  unfold Start
  rw [dispatch]
  unfold op_sort
  cases d with
  | zero => scratch_rest
  | succ d =>
    match xs with
    | [] => exact entry1
    | [_] => exact ret2
    | _::_::_ =>
      dsimp only
      scratch_rest

theorem op_map_ok (xs : Jobs τ) :
    Start (τ:=τ) (.map xs) := by
  unfold Start
  rw [dispatch]
  unfold op_map
  cases xs <;> try dsimp only
  all_goals repeat' split
  scratch_rest

theorem op_split_ok (d : Nat) (xs : Toks τ) :
    Start (τ:=τ) (.split d xs) := by
  unfold Start
  rw [dispatch]
  unfold op_split
  cases d <;> cases xs <;> dsimp only
  scratch_rest

theorem op_select_ok (d : Nat) (xs : Toks τ) :
    Start (τ:=τ) (.select d xs) := by
  unfold Start
  rw [dispatch]
  unfold op_select
  cases d <;> cases xs <;> dsimp only
  scratch_rest

theorem op_flatten_ok (t : Tree τ) :
    Start (τ:=τ) (.flatten t) := by
  unfold Start
  rw [dispatch]
  unfold op_flatten
  repeat' split
  scratch_rest

theorem op_concat_ok (xs : Toks τ) (ys : Toks τ) :
    Start (τ:=τ) (.concat xs ys) := by
  unfold Start
  rw [dispatch]
  unfold op_concat
  cases xs <;> try dsimp only
  all_goals repeat' split
  scratch_rest

theorem op_inject_ok (x : Token τ) (xs : Toks τ) :
    Start (τ:=τ) (.inject x xs) := by
  unfold Start
  rw [dispatch]
  unfold op_inject
  cases xs <;> dsimp only
  all_goals repeat' split
  scratch_rest

theorem op_replace_ok (t : Tree τ) (x : Token τ) :
    Start (τ:=τ) (.replace t x) := by
  unfold Start
  rw [dispatch]
  unfold op_replace
  scratch_rest

theorem op_insert_ok (x : Token τ) (t : Tree τ) :
    Start (τ:=τ) (.insert x t) := by
  unfold Start
  rw [dispatch]
  unfold op_insert
  repeat' split
  scratch_rest

theorem op_retire_ok (t : Tree τ) (path : Path) :
    Start (τ:=τ) (.retire t path) := by
  unfold Start
  rw [dispatch]
  unfold op_retire
  repeat' split
  scratch_rest

theorem op_setup_ok (w : Params) (xs : Jobs τ) :
    Start (τ:=τ) (.setup w xs) := by
  unfold Start
  rw [dispatch]
  unfold op_setup
  change Change (1+xs.length) (2*xs.length) xs.length (1+xs.length+(1+xs.length))
    (0+3*xs.length)
  constructor <;> omega

theorem op_route_ok (w : Params) (t : Tree τ) (s : Slots τ) (i : J τ) :
    Start (τ:=τ) (.route w t s i) := by
  unfold Start
  rw [dispatch]
  unfold op_route
  scratch_rest

theorem k_assignL_ok (s : Slots τ) (out : Payload τ .slots) :
    Finish (τ:=τ) (.assignL s) out := by
  unfold Finish
  rw [resume]
  unfold k_assignL
  scratch_rest

theorem k_assignR_ok (s : Slots τ) (out : Payload τ .slots) :
    Finish (τ:=τ) (.assignR s) out := by
  unfold Finish
  rw [resume]
  unfold k_assignR
  scratch_rest

theorem k_tabulate_ok (w : Params) (i : J τ) (out : Payload τ .slots) :
    Finish (τ:=τ) (.tabulate w i) out := by
  unfold Finish
  rw [resume]
  unfold k_tabulate
  scratch_rest

theorem k_bisect_ok (i : J τ) (out : Payload τ .halves) :
    Finish (τ:=τ) (.bisect i) out := by
  unfold Finish
  rw [resume]
  unfold k_bisect
  scratch_rest

theorem k_cut_ok (d : Nat) (out : Payload τ .halves) :
    Finish (τ:=τ) (.cut d) out := by
  unfold Finish
  rw [resume]
  unfold k_cut
  scratch_rest

theorem k_sortL_ok (d : Nat) (ys : Jobs τ) (out : Payload τ .jobs) :
    Finish (τ:=τ) (.sortL d ys) out := by
  unfold Finish
  rw [resume]
  unfold k_sortL
  scratch_rest

theorem k_sortR_ok (xs : Jobs τ) (out : Payload τ .jobs) :
    Finish (τ:=τ) (.sortR xs) out := by
  unfold Finish
  rw [resume]
  unfold k_sortR
  scratch_rest

theorem k_map_ok (x : Token τ) (out : Payload τ .tokens) :
    Finish (τ:=τ) (.map x) out := by
  unfold Finish
  rw [resume]
  unfold k_map
  scratch_rest

theorem k_split_ok (x : Token τ) (out : Payload τ .split) :
    Finish (τ:=τ) (.split x) out := by
  unfold Finish
  rw [resume]
  unfold k_split
  scratch_rest

theorem k_select_ok (d : Nat) (out : Payload τ .split) :
    Finish (τ:=τ) (.select d) out := by
  unfold Finish
  rw [resume]
  unfold k_select
  cases e : out.2 with
  | nil => scratch_rest
  | cons i ys =>
    refine plain ?_
    simp only [Instr.space,Frame.charge,Req.buffers,Frame.buffers,resultCells,e,List.length_cons]
    omega

theorem k_selectL_ok (d : Nat) (x : Token τ) (ys : Toks τ) (out : Payload τ .tree) :
    Finish (τ:=τ) (.selectL d x ys) out := by
  unfold Finish
  rw [resume]
  unfold k_selectL
  scratch_rest

theorem k_selectR_ok (x : Token τ) (l : Tree τ) (out : Payload τ .tree) :
    Finish (τ:=τ) (.selectR x l) out := by
  unfold Finish
  rw [resume]
  unfold k_selectR
  scratch_rest

theorem k_flatL_ok (x : Token τ) (r : Tree τ) (out : Payload τ .tokens) :
    Finish (τ:=τ) (.flatL x r) out := by
  unfold Finish
  rw [resume]
  unfold k_flatL
  scratch_rest

theorem k_flatR_ok (xs : Toks τ) (x : Token τ) (out : Payload τ .tokens) :
    Finish (τ:=τ) (.flatR xs x) out := by
  unfold Finish
  rw [resume]
  unfold k_flatR
  scratch_rest

theorem k_inject_ok (x : Token τ) (out : Payload τ .tokens) :
    Finish (τ:=τ) (.inject x) out := by
  unfold Finish
  rw [resume]
  unfold k_inject
  scratch_rest

theorem k_replaced_ok (out : Payload τ .tokens) :
    Finish (τ:=τ) (.replaced) out := by
  unfold Finish
  rw [resume]
  unfold k_replaced
  scratch_rest

theorem k_inserted_ok (out : Payload τ .tree) :
    Finish (τ:=τ) (.inserted) out := by
  unfold Finish
  rw [resume]
  unfold k_inserted
  scratch_rest

theorem k_insertL_ok (y : Token τ) (r : Tree τ) (out : Payload τ .moved) :
    Finish (τ:=τ) (.insertL y r) out := by
  unfold Finish
  rw [resume]
  unfold k_insertL
  scratch_rest

theorem k_insertR_ok (y : Token τ) (l : Tree τ) (out : Payload τ .moved) :
    Finish (τ:=τ) (.insertR y l) out := by
  unfold Finish
  rw [resume]
  unfold k_insertR
  scratch_rest

theorem k_retire_ok (r : Tree τ) (out : Payload τ .number) :
    Finish (τ:=τ) (.retire r) out := by
  unfold Finish
  rw [resume]
  unfold k_retire
  scratch_rest

theorem k_sorted_ok (w : Params) (xs : Jobs τ) (out : Payload τ .jobs) :
    Finish (τ:=τ) (.sorted w xs) out := by
  unfold Finish
  rw [resume]
  unfold k_sorted
  change Change (1+out.length+(1+xs.length)) (3*xs.length) 0 (1+out.length+(1+xs.length)) (0+3*xs.length)
  constructor <;> omega

theorem k_keys_ok (w : Params) (xs : Jobs τ) (out : Payload τ .tokens) :
    Finish (τ:=τ) (.keys w xs) out := by
  unfold Finish
  rw [resume]
  unfold k_keys
  change Change (1+out.length+(1+xs.length)) (3*xs.length) 0 (1+out.length+(1+xs.length)) (0+3*xs.length)
  constructor <;> omega

theorem k_spatial_ok (w : Params) (xs : Jobs τ) (out : Payload τ .tree) :
    Finish (τ:=τ) (.spatial w xs) out := by
  unfold Finish
  rw [resume]
  unfold k_spatial
  change Change (1+0+(1+xs.length)) (3*xs.length) 0 (1+xs.length+(1+0)) (3*xs.length+0)
  constructor <;> omega

theorem k_dictionary_ok (t : Tree τ) (out : Payload τ .slots) :
    Finish (τ:=τ) (.dictionary t) out := by
  unfold Finish
  rw [resume]
  unfold k_dictionary
  scratch_rest

theorem k_insertedAt_ok (w : Params) (t : Tree τ) (s : Slots τ) (i : J τ) (out : Payload τ .moved) :
    Finish (τ:=τ) (.insertedAt w t s i) out := by
  unfold Finish
  rw [resume]
  unfold k_insertedAt
  scratch_rest

theorem k_retired_ok (w : Params) (s : Slots τ) (i : J τ) (t : Tree τ) (path : Path) (out : Payload τ .number) :
    Finish (τ:=τ) (.retired w s i t path) out := by
  unfold Finish
  rw [resume]
  unfold k_retired
  scratch_rest

theorem k_assigned_ok (t : Tree τ) (path : Path) (out : Payload τ .slots) :
    Finish (τ:=τ) (.assigned t path) out := by
  unfold Finish
  rw [resume]
  unfold k_assigned
  scratch_rest

end Scratch
end Engine
end Interval.Live
