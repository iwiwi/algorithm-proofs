module

public import Interval.HostTree

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Host

theorem k_spatial_ok (w : Params) (xs : Jobs τ) (out : Payload τ .tree) :
    Returns (τ:=τ) (.spatial w xs) out := by
  apply resumeAt
  rw [resume]
  unfold k_spatial
  refine ⟨sameLoad ?_ (Nat.le_refl _),True.intro,fun _ _ _ _ => True.intro⟩
  exact (Nat.zero_add (vertices out)).symm

theorem k_dictionary_ok (t : Tree τ) (out : Payload τ .slots) :
    Returns (τ:=τ) (.dictionary t) out := by
  apply resumeAt
  rw [resume]
  unfold k_dictionary
  refine ⟨sameLoad ?_ (Nat.le_refl _),True.intro⟩
  exact Nat.add_comm (nodes out) (vertices t)

theorem k_insertedAt_ok (w : Params) (t : Tree τ) (s : Slots τ) (i : J τ) (out : Payload τ .moved) (ok : expects (τ:=τ) (.insertedAt w t s i) out) :
    Returns (τ:=τ) (.insertedAt w t s i) out := by
  apply resumeAt
  rw [resume]
  unfold k_insertedAt
  change Shape w.w s ∧ fringe t out.2 = fringe out.1 out.2 at ok
  have h := exchange ok.2
  refine ⟨sameLoad ?_ ?_,True.intro,fun _ _ _ _ => ok.1⟩
  · change cut out.1 out.2+(vertices t+nodes s) = cut t out.2+(vertices out.1+nodes s)
    omega
  · change cut t out.2 + 0 ≤ 0+vertices t
    rw [Nat.zero_add]
    exact le t out.2

theorem k_retired_ok (w : Params) (s : Slots τ) (i : J τ) (t : Tree τ) (path : Path) (out : Payload τ .number) (ok : expects (τ:=τ) (.retired w s i t path) out) :
    Returns (τ:=τ) (.retired w s i t path) out := by
  apply resumeAt
  rw [resume]
  unfold k_retired
  refine ⟨sameLoad ?_ (Nat.le_refl _),ok,fun _ _ _ _ => True.intro⟩
  change 0+(vertices t+nodes s) = nodes s+vertices t
  omega

theorem k_assigned_ok (t : Tree τ) (path : Path) (out : Payload τ .slots) :
    Returns (τ:=τ) (.assigned t path) out := by
  apply resumeAt
  rw [resume]
  unfold k_assigned
  refine ⟨sameLoad ?_ (Nat.le_refl _),True.intro⟩
  exact Nat.add_comm (nodes out) (vertices t)

theorem op_lookup_ok (s : Slots τ) (d : Nat) (k : Nat) :
    Starts (τ:=τ) (.lookup s d k) := by
  apply openReq
  rw [dispatch]
  unfold op_lookup
  repeat' split
  host_flat

theorem op_bisect_ok (d : Nat) (xs : Jobs τ) :
    Starts (τ:=τ) (.bisect d xs) := by
  apply openReq
  rw [dispatch]
  unfold op_bisect
  repeat' split
  host_flat

theorem op_weave_ok (xs : Jobs τ) (ys : Jobs τ) :
    Starts (τ:=τ) (.weave xs ys) := by
  apply openReq
  rw [dispatch]
  unfold op_weave
  repeat' split
  host_flat

theorem op_sort_ok (d : Nat) (xs : Jobs τ) :
    Starts (τ:=τ) (.sort d xs) := by
  apply openReq
  rw [dispatch]
  unfold op_sort
  try dsimp only
  repeat' split
  host_flat

theorem op_map_ok (xs : Jobs τ) :
    Starts (τ:=τ) (.map xs) := by
  apply openReq
  rw [dispatch]
  unfold op_map
  repeat' split
  host_flat

theorem op_split_ok (d : Nat) (xs : Toks τ) :
    Starts (τ:=τ) (.split d xs) := by
  apply openReq
  rw [dispatch]
  unfold op_split
  repeat' split
  host_flat

theorem op_select_ok (d : Nat) (xs : Toks τ) :
    Starts (τ:=τ) (.select d xs) := by
  apply openReq
  rw [dispatch]
  unfold op_select
  repeat' split
  host_flat

theorem op_flatten_ok (t : Tree τ) :
    Starts (τ:=τ) (.flatten t) := by
  apply openReq
  rw [dispatch]
  unfold op_flatten
  repeat' split
  host_flat

theorem op_concat_ok (xs : Toks τ) (ys : Toks τ) :
    Starts (τ:=τ) (.concat xs ys) := by
  apply openReq
  rw [dispatch]
  unfold op_concat
  repeat' split
  host_flat

theorem op_inject_ok (x : Token τ) (xs : Toks τ) :
    Starts (τ:=τ) (.inject x xs) := by
  apply openReq
  rw [dispatch]
  unfold op_inject
  repeat' split
  host_flat

theorem op_replace_ok (t : Tree τ) (x : Token τ) :
    Starts (τ:=τ) (.replace t x) := by
  apply openReq
  rw [dispatch]
  unfold op_replace
  host_flat

theorem op_setup_ok (w : Params) (xs : Jobs τ) :
    Starts (τ:=τ) (.setup w xs) := by
  apply openReq
  rw [dispatch]
  unfold op_setup
  host_flat

theorem k_bisect_ok (i : J τ) (out : Payload τ .halves) :
    Returns (τ:=τ) (.bisect i) out := by
  apply resumeAt
  rw [resume]
  unfold k_bisect
  host_flat

theorem k_cut_ok (d : Nat) (out : Payload τ .halves) :
    Returns (τ:=τ) (.cut d) out := by
  apply resumeAt
  rw [resume]
  unfold k_cut
  host_flat

theorem k_sortL_ok (d : Nat) (ys : Jobs τ) (out : Payload τ .jobs) :
    Returns (τ:=τ) (.sortL d ys) out := by
  apply resumeAt
  rw [resume]
  unfold k_sortL
  host_flat

theorem k_sortR_ok (xs : Jobs τ) (out : Payload τ .jobs) :
    Returns (τ:=τ) (.sortR xs) out := by
  apply resumeAt
  rw [resume]
  unfold k_sortR
  host_flat

theorem k_map_ok (x : Token τ) (out : Payload τ .tokens) :
    Returns (τ:=τ) (.map x) out := by
  apply resumeAt
  rw [resume]
  unfold k_map
  host_flat

theorem k_split_ok (x : Token τ) (out : Payload τ .split) :
    Returns (τ:=τ) (.split x) out := by
  apply resumeAt
  rw [resume]
  unfold k_split
  host_flat

theorem k_select_ok (d : Nat) (out : Payload τ .split) :
    Returns (τ:=τ) (.select d) out := by
  apply resumeAt
  rw [resume]
  unfold k_select
  repeat' split
  host_flat

theorem k_flatL_ok (x : Token τ) (r : Tree τ) (out : Payload τ .tokens) :
    Returns (τ:=τ) (.flatL x r) out := by
  apply resumeAt
  rw [resume]
  unfold k_flatL
  host_flat

theorem k_flatR_ok (xs : Toks τ) (x : Token τ) (out : Payload τ .tokens) :
    Returns (τ:=τ) (.flatR xs x) out := by
  apply resumeAt
  rw [resume]
  unfold k_flatR
  host_flat

theorem k_inject_ok (x : Token τ) (out : Payload τ .tokens) :
    Returns (τ:=τ) (.inject x) out := by
  apply resumeAt
  rw [resume]
  unfold k_inject
  host_flat

theorem k_replaced_ok (out : Payload τ .tokens) :
    Returns (τ:=τ) (.replaced) out := by
  apply resumeAt
  rw [resume]
  unfold k_replaced
  host_flat

theorem k_sorted_ok (w : Params) (xs : Jobs τ) (out : Payload τ .jobs) :
    Returns (τ:=τ) (.sorted w xs) out := by
  apply resumeAt
  rw [resume]
  unfold k_sorted
  host_flat

theorem k_keys_ok (w : Params) (xs : Jobs τ) (out : Payload τ .tokens) :
    Returns (τ:=τ) (.keys w xs) out := by
  apply resumeAt
  rw [resume]
  unfold k_keys
  host_flat

end Host
end Engine
end Interval.Live
