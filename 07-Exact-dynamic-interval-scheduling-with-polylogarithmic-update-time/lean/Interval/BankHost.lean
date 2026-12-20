module

public import Interval.BankLayers

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Storage

theorem op_lookup_safe (s : Slots τ) (d : Nat) (k : Nat) :
    Entry (τ:=τ) (.lookup s d k) := by
  intro σ ok
  rw [dispatch]
  unfold op_lookup
  apply same
  repeat' split
  all_goals first | exact True.intro | exact And.intro True.intro True.intro

theorem op_assign_safe (s : Slots τ) (v : Option (J τ)) (d : Nat) (k : Nat) :
    Entry (τ:=τ) (.assign s v d k) := by
  intro σ ok
  rw [dispatch]
  unfold op_assign
  apply same
  repeat' split
  all_goals first | exact True.intro | exact And.intro True.intro True.intro

theorem op_tabulate_safe (w : Params) (xs : Jobs τ) :
    Entry (τ:=τ) (.tabulate w xs) := by
  intro σ ok
  rw [dispatch]
  unfold op_tabulate
  apply same
  repeat' split
  all_goals first | exact True.intro | exact And.intro True.intro True.intro

theorem op_bisect_safe (d : Nat) (xs : Jobs τ) :
    Entry (τ:=τ) (.bisect d xs) := by
  intro σ ok
  rw [dispatch]
  unfold op_bisect
  apply same
  repeat' split
  all_goals first | exact True.intro | exact And.intro True.intro True.intro

theorem op_weave_safe (xs : Jobs τ) (ys : Jobs τ) :
    Entry (τ:=τ) (.weave xs ys) := by
  intro σ ok
  rw [dispatch]
  unfold op_weave
  apply same
  repeat' split
  all_goals first | exact True.intro | exact And.intro True.intro True.intro

theorem op_sort_safe (d : Nat) (xs : Jobs τ) :
    Entry (τ:=τ) (.sort d xs) := by
  intro σ ok
  rw [dispatch]
  unfold op_sort
  apply same
  repeat' split
  all_goals first | exact True.intro | exact And.intro True.intro True.intro

theorem op_map_safe (xs : Jobs τ) :
    Entry (τ:=τ) (.map xs) := by
  intro σ ok
  rw [dispatch]
  unfold op_map
  apply same
  repeat' split
  all_goals first | exact True.intro | exact And.intro True.intro True.intro

theorem op_split_safe (d : Nat) (xs : Toks τ) :
    Entry (τ:=τ) (.split d xs) := by
  intro σ ok
  rw [dispatch]
  unfold op_split
  apply same
  repeat' split
  all_goals first | exact True.intro | exact And.intro True.intro True.intro

theorem op_select_safe (d : Nat) (xs : Toks τ) :
    Entry (τ:=τ) (.select d xs) := by
  intro σ ok
  rw [dispatch]
  unfold op_select
  apply same
  repeat' split
  all_goals first | exact True.intro | exact And.intro True.intro True.intro

theorem op_flatten_safe (t : Tree τ) :
    Entry (τ:=τ) (.flatten t) := by
  intro σ ok
  rw [dispatch]
  unfold op_flatten
  apply same
  repeat' split
  all_goals first | exact True.intro | exact And.intro True.intro True.intro

theorem op_concat_safe (xs : Toks τ) (ys : Toks τ) :
    Entry (τ:=τ) (.concat xs ys) := by
  intro σ ok
  rw [dispatch]
  unfold op_concat
  apply same
  repeat' split
  all_goals first | exact True.intro | exact And.intro True.intro True.intro

theorem op_inject_safe (x : Token τ) (xs : Toks τ) :
    Entry (τ:=τ) (.inject x xs) := by
  intro σ ok
  rw [dispatch]
  unfold op_inject
  apply same
  repeat' split
  all_goals first | exact True.intro | exact And.intro True.intro True.intro

theorem op_replace_safe (t : Tree τ) (x : Token τ) :
    Entry (τ:=τ) (.replace t x) := by
  intro σ ok
  rw [dispatch]
  unfold op_replace
  apply same
  first | exact True.intro | exact And.intro True.intro True.intro

theorem op_insert_safe (x : Token τ) (t : Tree τ) :
    Entry (τ:=τ) (.insert x t) := by
  intro σ ok
  rw [dispatch]
  unfold op_insert
  apply same
  repeat' split
  all_goals first | exact True.intro | exact And.intro True.intro True.intro

theorem op_retire_safe (t : Tree τ) (path : Path) :
    Entry (τ:=τ) (.retire t path) := by
  intro σ ok
  rw [dispatch]
  unfold op_retire
  apply same
  repeat' split
  all_goals first | exact True.intro | exact And.intro True.intro True.intro

theorem op_setup_safe (w : Params) (xs : Jobs τ) :
    Entry (τ:=τ) (.setup w xs) := by
  intro σ ok
  rw [dispatch]
  unfold op_setup
  apply same
  first | exact True.intro | exact And.intro True.intro True.intro

theorem op_route_safe (w : Params) (t : Tree τ) (s : Slots τ) (i : J τ) :
    Entry (τ:=τ) (.route w t s i) := by
  intro σ ok
  rw [dispatch]
  unfold op_route
  apply same
  first | exact True.intro | exact And.intro True.intro True.intro

theorem k_assignL_safe (s : Slots τ) :
    Return (τ:=τ) (.assignL s) := by
  intro σ out ok seen
  rw [resume]
  unfold k_assignL
  apply same
  first | exact True.intro | exact And.intro True.intro True.intro

theorem k_assignR_safe (s : Slots τ) :
    Return (τ:=τ) (.assignR s) := by
  intro σ out ok seen
  rw [resume]
  unfold k_assignR
  apply same
  first | exact True.intro | exact And.intro True.intro True.intro

theorem k_tabulate_safe (w : Params) (i : J τ) :
    Return (τ:=τ) (.tabulate w i) := by
  intro σ out ok seen
  rw [resume]
  unfold k_tabulate
  apply same
  first | exact True.intro | exact And.intro True.intro True.intro

theorem k_bisect_safe (i : J τ) :
    Return (τ:=τ) (.bisect i) := by
  intro σ out ok seen
  rw [resume]
  unfold k_bisect
  apply same
  first | exact True.intro | exact And.intro True.intro True.intro

theorem k_cut_safe (d : Nat) :
    Return (τ:=τ) (.cut d) := by
  intro σ out ok seen
  rw [resume]
  unfold k_cut
  apply same
  first | exact True.intro | exact And.intro True.intro True.intro

theorem k_sortL_safe (d : Nat) (ys : Jobs τ) :
    Return (τ:=τ) (.sortL d ys) := by
  intro σ out ok seen
  rw [resume]
  unfold k_sortL
  apply same
  first | exact True.intro | exact And.intro True.intro True.intro

theorem k_sortR_safe (xs : Jobs τ) :
    Return (τ:=τ) (.sortR xs) := by
  intro σ out ok seen
  rw [resume]
  unfold k_sortR
  apply same
  first | exact True.intro | exact And.intro True.intro True.intro

theorem k_map_safe (x : Token τ) :
    Return (τ:=τ) (.map x) := by
  intro σ out ok seen
  rw [resume]
  unfold k_map
  apply same
  first | exact True.intro | exact And.intro True.intro True.intro

theorem k_split_safe (x : Token τ) :
    Return (τ:=τ) (.split x) := by
  intro σ out ok seen
  rw [resume]
  unfold k_split
  apply same
  first | exact True.intro | exact And.intro True.intro True.intro

theorem k_select_safe (d : Nat) :
    Return (τ:=τ) (.select d) := by
  intro σ out ok seen
  rw [resume]
  unfold k_select
  apply same
  repeat' split
  all_goals first | exact True.intro | exact And.intro True.intro True.intro

theorem k_selectL_safe (d : Nat) (x : Token τ) (ys : Toks τ) :
    Return (τ:=τ) (.selectL d x ys) := by
  intro σ out ok seen
  rw [resume]
  unfold k_selectL
  apply same
  first | exact True.intro | exact And.intro True.intro True.intro

theorem k_selectR_safe (x : Token τ) (l : Tree τ) :
    Return (τ:=τ) (.selectR x l) := by
  intro σ out ok seen
  rw [resume]
  unfold k_selectR
  apply same
  first | exact True.intro | exact And.intro True.intro True.intro

theorem k_flatL_safe (x : Token τ) (r : Tree τ) :
    Return (τ:=τ) (.flatL x r) := by
  intro σ out ok seen
  rw [resume]
  unfold k_flatL
  apply same
  first | exact True.intro | exact And.intro True.intro True.intro

theorem k_flatR_safe (xs : Toks τ) (x : Token τ) :
    Return (τ:=τ) (.flatR xs x) := by
  intro σ out ok seen
  rw [resume]
  unfold k_flatR
  apply same
  first | exact True.intro | exact And.intro True.intro True.intro

theorem k_inject_safe (x : Token τ) :
    Return (τ:=τ) (.inject x) := by
  intro σ out ok seen
  rw [resume]
  unfold k_inject
  apply same
  first | exact True.intro | exact And.intro True.intro True.intro

theorem k_replaced_safe  :
    Return (τ:=τ) (.replaced) := by
  intro σ out ok seen
  rw [resume]
  unfold k_replaced
  apply same
  first | exact True.intro | exact And.intro True.intro True.intro

theorem k_inserted_safe  :
    Return (τ:=τ) (.inserted) := by
  intro σ out ok seen
  rw [resume]
  unfold k_inserted
  apply same
  first | exact True.intro | exact And.intro True.intro True.intro

theorem k_insertL_safe (y : Token τ) (r : Tree τ) :
    Return (τ:=τ) (.insertL y r) := by
  intro σ out ok seen
  rw [resume]
  unfold k_insertL
  apply same
  first | exact True.intro | exact And.intro True.intro True.intro

theorem k_insertR_safe (y : Token τ) (l : Tree τ) :
    Return (τ:=τ) (.insertR y l) := by
  intro σ out ok seen
  rw [resume]
  unfold k_insertR
  apply same
  first | exact True.intro | exact And.intro True.intro True.intro

theorem k_retire_safe (r : Tree τ) :
    Return (τ:=τ) (.retire r) := by
  intro σ out ok seen
  rw [resume]
  unfold k_retire
  apply same
  first | exact True.intro | exact And.intro True.intro True.intro

theorem k_sorted_safe (w : Params) (xs : Jobs τ) :
    Return (τ:=τ) (.sorted w xs) := by
  intro σ out ok seen
  rw [resume]
  unfold k_sorted
  apply same
  first | exact True.intro | exact And.intro True.intro True.intro

theorem k_keys_safe (w : Params) (xs : Jobs τ) :
    Return (τ:=τ) (.keys w xs) := by
  intro σ out ok seen
  rw [resume]
  unfold k_keys
  apply same
  first | exact True.intro | exact And.intro True.intro True.intro

theorem k_spatial_safe (w : Params) (xs : Jobs τ) :
    Return (τ:=τ) (.spatial w xs) := by
  intro σ out ok seen
  rw [resume]
  unfold k_spatial
  apply same
  first | exact True.intro | exact And.intro True.intro True.intro

theorem k_dictionary_safe (t : Tree τ) :
    Return (τ:=τ) (.dictionary t) := by
  intro σ out ok seen
  rw [resume]
  unfold k_dictionary
  apply same
  first | exact True.intro | exact And.intro True.intro True.intro

theorem k_insertedAt_safe (w : Params) (t : Tree τ) (s : Slots τ) (i : J τ) :
    Return (τ:=τ) (.insertedAt w t s i) := by
  intro σ out ok seen
  rw [resume]
  unfold k_insertedAt
  apply same
  first | exact True.intro | exact And.intro True.intro True.intro

theorem k_retired_safe (w : Params) (s : Slots τ) (i : J τ) (t : Tree τ) (path : Path) :
    Return (τ:=τ) (.retired w s i t path) := by
  intro σ out ok seen
  rw [resume]
  unfold k_retired
  apply same
  first | exact True.intro | exact And.intro True.intro True.intro

theorem k_assigned_safe (t : Tree τ) (path : Path) :
    Return (τ:=τ) (.assigned t path) := by
  intro σ out ok seen
  rw [resume]
  unfold k_assigned
  apply same
  first | exact True.intro | exact And.intro True.intro True.intro

end Storage
end Engine
end Interval.Live
