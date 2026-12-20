module

public import Interval.CounterLayers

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

theorem op_lookup_ok (s : Slots τ) (d : Nat) (k : Nat) :
    Start (τ:=τ) (.lookup s d k) := by
  unfold Start
  rw [dispatch]
  unfold op_lookup
  repeat' split
  counter_close

theorem op_assign_ok (s : Slots τ) (v : Option (J τ)) (d : Nat) (k : Nat) :
    Start (τ:=τ) (.assign s v d k) := by
  unfold Start
  rw [dispatch]
  unfold op_assign
  have le : nodes s.left + nodes s.right ≤ nodes s := by
    cases s <;> simp only [Slots.left,Slots.right,nodes] <;> omega
  cases d with
  | zero => exact ⟨show 1 ≤ nodes s + 2 by omega,Nat.le_refl _⟩
  | succ d =>
    dsimp only
    split
    · exact ⟨show nodes s.left + nodes s.right ≤ nodes s + 2 by omega,Nat.le_refl _⟩
    · exact ⟨show nodes s.right + nodes s.left ≤ nodes s + 2 by omega,Nat.le_refl _⟩

theorem op_tabulate_ok (w : Params) (xs : Jobs τ) :
    Start (τ:=τ) (.tabulate w xs) := by
  unfold Start
  rw [dispatch]
  unfold op_tabulate
  repeat' split
  counter_close

theorem op_bisect_ok (d : Nat) (xs : Jobs τ) :
    Start (τ:=τ) (.bisect d xs) := by
  unfold Start
  rw [dispatch]
  unfold op_bisect
  repeat' split
  counter_close

theorem op_weave_ok (xs : Jobs τ) (ys : Jobs τ) :
    Start (τ:=τ) (.weave xs ys) := by
  unfold Start
  rw [dispatch]
  unfold op_weave
  repeat' split
  counter_close

theorem op_sort_ok (d : Nat) (xs : Jobs τ) :
    Start (τ:=τ) (.sort d xs) := by
  unfold Start
  rw [dispatch]
  unfold op_sort
  try dsimp only
  repeat' split
  counter_close

theorem op_map_ok (xs : Jobs τ) :
    Start (τ:=τ) (.map xs) := by
  unfold Start
  rw [dispatch]
  unfold op_map
  repeat' split
  counter_close

theorem op_split_ok (d : Nat) (xs : Toks τ) :
    Start (τ:=τ) (.split d xs) := by
  unfold Start
  rw [dispatch]
  unfold op_split
  repeat' split
  counter_close

theorem op_select_ok (d : Nat) (xs : Toks τ) :
    Start (τ:=τ) (.select d xs) := by
  unfold Start
  rw [dispatch]
  unfold op_select
  repeat' split
  counter_close

theorem op_flatten_ok (t : Tree τ) :
    Start (τ:=τ) (.flatten t) := by
  unfold Start
  rw [dispatch]
  unfold op_flatten
  repeat' split
  counter_close

theorem op_concat_ok (xs : Toks τ) (ys : Toks τ) :
    Start (τ:=τ) (.concat xs ys) := by
  unfold Start
  rw [dispatch]
  unfold op_concat
  repeat' split
  counter_close

theorem op_inject_ok (x : Token τ) (xs : Toks τ) :
    Start (τ:=τ) (.inject x xs) := by
  unfold Start
  rw [dispatch]
  unfold op_inject
  repeat' split
  counter_close

theorem op_replace_ok (t : Tree τ) (x : Token τ) :
    Start (τ:=τ) (.replace t x) := by
  unfold Start
  rw [dispatch]
  unfold op_replace
  counter_close

theorem op_insert_ok (x : Token τ) (t : Tree τ) :
    Start (τ:=τ) (.insert x t) := by
  unfold Start
  rw [dispatch]
  unfold op_insert
  repeat' split
  counter_close

theorem op_retire_ok (t : Tree τ) (path : Path) :
    Start (τ:=τ) (.retire t path) := by
  unfold Start
  rw [dispatch]
  unfold op_retire
  repeat' split
  counter_close

theorem op_setup_ok (w : Params) (xs : Jobs τ) :
    Start (τ:=τ) (.setup w xs) := by
  unfold Start
  rw [dispatch]
  unfold op_setup
  counter_close

theorem op_route_ok (w : Params) (t : Tree τ) (s : Slots τ) (i : J τ) :
    Start (τ:=τ) (.route w t s i) := by
  unfold Start
  rw [dispatch]
  unfold op_route
  counter_close

theorem k_assignL_ok (s : Slots τ) (out : Payload τ .slots) :
    Finish (τ:=τ) (.assignL s) out := by
  unfold Finish
  rw [resume]
  unfold k_assignL
  counter_close

theorem k_assignR_ok (s : Slots τ) (out : Payload τ .slots) :
    Finish (τ:=τ) (.assignR s) out := by
  unfold Finish
  rw [resume]
  unfold k_assignR
  counter_close

theorem k_tabulate_ok (w : Params) (i : J τ) (out : Payload τ .slots) :
    Finish (τ:=τ) (.tabulate w i) out := by
  unfold Finish
  rw [resume]
  unfold k_tabulate
  counter_close

theorem k_bisect_ok (i : J τ) (out : Payload τ .halves) :
    Finish (τ:=τ) (.bisect i) out := by
  unfold Finish
  rw [resume]
  unfold k_bisect
  counter_close

theorem k_cut_ok (d : Nat) (out : Payload τ .halves) :
    Finish (τ:=τ) (.cut d) out := by
  unfold Finish
  rw [resume]
  unfold k_cut
  counter_close

theorem k_sortL_ok (d : Nat) (ys : Jobs τ) (out : Payload τ .jobs) :
    Finish (τ:=τ) (.sortL d ys) out := by
  unfold Finish
  rw [resume]
  unfold k_sortL
  counter_close

theorem k_sortR_ok (xs : Jobs τ) (out : Payload τ .jobs) :
    Finish (τ:=τ) (.sortR xs) out := by
  unfold Finish
  rw [resume]
  unfold k_sortR
  counter_close

theorem k_map_ok (x : Token τ) (out : Payload τ .tokens) :
    Finish (τ:=τ) (.map x) out := by
  unfold Finish
  rw [resume]
  unfold k_map
  counter_close

theorem k_split_ok (x : Token τ) (out : Payload τ .split) :
    Finish (τ:=τ) (.split x) out := by
  unfold Finish
  rw [resume]
  unfold k_split
  counter_close

theorem k_select_ok (d : Nat) (out : Payload τ .split) :
    Finish (τ:=τ) (.select d) out := by
  unfold Finish
  rw [resume]
  unfold k_select
  repeat' split
  counter_close

theorem k_selectL_ok (d : Nat) (x : Token τ) (ys : Toks τ) (out : Payload τ .tree) :
    Finish (τ:=τ) (.selectL d x ys) out := by
  unfold Finish
  rw [resume]
  unfold k_selectL
  counter_close

theorem k_selectR_ok (x : Token τ) (l : Tree τ) (out : Payload τ .tree) :
    Finish (τ:=τ) (.selectR x l) out := by
  unfold Finish
  rw [resume]
  unfold k_selectR
  counter_close

theorem k_flatL_ok (x : Token τ) (r : Tree τ) (out : Payload τ .tokens) :
    Finish (τ:=τ) (.flatL x r) out := by
  unfold Finish
  rw [resume]
  unfold k_flatL
  counter_close

theorem k_flatR_ok (xs : Toks τ) (x : Token τ) (out : Payload τ .tokens) :
    Finish (τ:=τ) (.flatR xs x) out := by
  unfold Finish
  rw [resume]
  unfold k_flatR
  counter_close

theorem k_inject_ok (x : Token τ) (out : Payload τ .tokens) :
    Finish (τ:=τ) (.inject x) out := by
  unfold Finish
  rw [resume]
  unfold k_inject
  counter_close

theorem k_replaced_ok (out : Payload τ .tokens) :
    Finish (τ:=τ) (.replaced) out := by
  unfold Finish
  rw [resume]
  unfold k_replaced
  counter_close

theorem k_inserted_ok (out : Payload τ .tree) :
    Finish (τ:=τ) (.inserted) out := by
  unfold Finish
  rw [resume]
  unfold k_inserted
  counter_close

theorem k_insertL_ok (y : Token τ) (r : Tree τ) (out : Payload τ .moved) :
    Finish (τ:=τ) (.insertL y r) out := by
  unfold Finish
  rw [resume]
  unfold k_insertL
  counter_close

theorem k_insertR_ok (y : Token τ) (l : Tree τ) (out : Payload τ .moved) :
    Finish (τ:=τ) (.insertR y l) out := by
  unfold Finish
  rw [resume]
  unfold k_insertR
  counter_close

theorem k_retire_ok (r : Tree τ) (out : Payload τ .number) :
    Finish (τ:=τ) (.retire r) out := by
  unfold Finish
  rw [resume]
  unfold k_retire
  counter_close

theorem k_sorted_ok (w : Params) (xs : Jobs τ) (out : Payload τ .jobs) :
    Finish (τ:=τ) (.sorted w xs) out := by
  unfold Finish
  rw [resume]
  unfold k_sorted
  counter_close

theorem k_keys_ok (w : Params) (xs : Jobs τ) (out : Payload τ .tokens) :
    Finish (τ:=τ) (.keys w xs) out := by
  unfold Finish
  rw [resume]
  unfold k_keys
  counter_close

theorem k_spatial_ok (w : Params) (xs : Jobs τ) (out : Payload τ .tree) :
    Finish (τ:=τ) (.spatial w xs) out := by
  unfold Finish
  rw [resume]
  unfold k_spatial
  counter_close

theorem k_dictionary_ok (t : Tree τ) (out : Payload τ .slots) :
    Finish (τ:=τ) (.dictionary t) out := by
  unfold Finish
  rw [resume]
  unfold k_dictionary
  counter_close

theorem k_insertedAt_ok (w : Params) (t : Tree τ) (s : Slots τ) (i : J τ) (out : Payload τ .moved) :
    Finish (τ:=τ) (.insertedAt w t s i) out := by
  unfold Finish
  rw [resume]
  unfold k_insertedAt
  counter_close

theorem k_retired_ok (w : Params) (s : Slots τ) (i : J τ) (t : Tree τ) (path : Path) (out : Payload τ .number) :
    Finish (τ:=τ) (.retired w s i t path) out := by
  unfold Finish
  rw [resume]
  unfold k_retired
  counter_close

theorem k_assigned_ok (t : Tree τ) (path : Path) (out : Payload τ .slots) :
    Finish (τ:=τ) (.assigned t path) out := by
  unfold Finish
  rw [resume]
  unfold k_assigned
  counter_close

end Counter
end Registers
end Engine
end Interval.Live
