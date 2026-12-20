module

public import Interval.BankBatch

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Storage

theorem op_append_safe (xs : Jobs τ) (ys : Jobs τ) :
    Entry (τ:=τ) (.append xs ys) := by
  intro σ ok
  rw [dispatch]
  unfold op_append
  apply same
  repeat' split
  all_goals first | exact True.intro | exact And.intro True.intro True.intro

theorem op_enumerate_safe (h : Heap τ) (n : Nat) (p : Ptr τ) :
    Entry (τ:=τ) (.enumerate h n p) := by
  intro σ ok
  rw [dispatch]
  unfold op_enumerate
  change Sees σ h at ok
  apply same
  repeat' split
  all_goals first | exact True.intro | exact And.intro ok ok

theorem op_partition_safe (x : Token τ) (xs : Jobs τ) :
    Entry (τ:=τ) (.partition x xs) := by
  intro σ ok
  rw [dispatch]
  unfold op_partition
  apply same
  repeat' split
  all_goals first | exact True.intro | exact And.intro True.intro True.intro

theorem op_construct_safe (w : Params) (z : Fence τ) (t : Tree τ) (h : Heap τ) (xs : Jobs τ) (s : Base τ) :
    Entry (τ:=τ) (.construct w z t h xs s) := by
  intro σ ok
  rw [dispatch]
  unfold op_construct
  change h = σ.live at ok
  apply same
  repeat' split
  all_goals first | exact ok | exact And.intro True.intro ok

theorem op_rejoin_safe (w : Params) (z : Fence τ) (x : Token τ) (h : Heap τ) (old : Rgn τ) (s : Base τ) (l : Rgn τ) (r : Rgn τ) (y : Point τ) (size : Nat) :
    Entry (τ:=τ) (.rejoin w z x h old s l r y size) := by
  intro σ ok
  rw [dispatch]
  unfold op_rejoin
  change h = σ.live at ok
  apply same
  exact And.intro (seeing ok) ok

theorem op_revise_safe (w : Params) (z : Fence τ) (i : J τ) (t : Tree τ) (h : Heap τ) (u : Rgn τ) (s : Base τ) :
    Entry (τ:=τ) (.revise w z i t h u s) := by
  intro σ ok
  rw [dispatch]
  unfold op_revise
  change h = σ.live at ok
  apply same
  repeat' split
  all_goals first | exact ok | exact And.intro ok (seeing ok) | exact And.intro ok True.intro

theorem op_move_safe (w : Params) (z : Fence τ) (path : Path) (t : Tree τ) (h : Heap τ) (u : Rgn τ) (s : Base τ) :
    Entry (τ:=τ) (.move w z path t h u s) := by
  intro σ ok
  rw [dispatch]
  unfold op_move
  change h = σ.live at ok
  apply same
  repeat' split
  all_goals first | exact And.intro (seeing ok) ok | exact And.intro ok True.intro | exact ok

theorem op_sweep_safe (g : Heap τ) (t : Tree τ) (h : Heap τ) (u : Rgn τ) (s : Base τ) :
    Entry (τ:=τ) (.sweep g t h u s) := by
  intro σ ok
  rw [dispatch]
  unfold op_sweep
  change Sees σ g ∧ h = σ.live at ok
  apply same
  repeat' split
  all_goals first | exact ok.2 | exact And.intro ok ok.1

theorem k_cons_safe (i : J τ) :
    Return (τ:=τ) (.cons i) := by
  intro σ out ok seen
  rw [resume]
  unfold k_cons
  apply same
  exact True.intro

theorem k_listedL_safe (h : Heap τ) (n : Nat) (p : Ptr τ) :
    Return (τ:=τ) (.listedL h n p) := by
  intro σ out ok seen
  rw [resume]
  unfold k_listedL
  change Sees σ h at ok
  apply same
  exact And.intro ok True.intro

theorem k_listedR_safe (xs : Jobs τ) :
    Return (τ:=τ) (.listedR xs) := by
  intro σ out ok seen
  rw [resume]
  unfold k_listedR
  apply same
  exact True.intro

theorem k_partition_safe (i : J τ) (left : Bool) :
    Return (τ:=τ) (.partition i left) := by
  intro σ out ok seen
  rw [resume]
  unfold k_partition
  apply same
  repeat' split
  all_goals exact True.intro

theorem k_divide_safe (w : Params) (z : Fence τ) (x : Token τ) (l : Tree τ) (r : Tree τ) (h : Heap τ) (s : Base τ) :
    Return (τ:=τ) (.divide w z x l r h s) := by
  intro σ out ok seen
  rw [resume]
  unfold k_divide
  change h = σ.live at ok
  apply same
  exact And.intro ok True.intro

theorem k_madeL_safe (w : Params) (z : Fence τ) (x : Token τ) (r : Tree τ) (ys : Jobs τ) (base : Ptr τ) (s : Base τ) :
    Return (τ:=τ) (.madeL w z x r ys base s) := by
  intro σ out ok seen
  rw [resume]
  unfold k_madeL
  change out.mem = σ.live at seen
  apply same
  exact And.intro seen True.intro

theorem k_madeR_safe (w : Params) (z : Fence τ) (x : Token τ) (l : Rgn τ) (base : Ptr τ) (d : Nat) :
    Return (τ:=τ) (.madeR w z x l base d) := by
  intro σ out ok seen
  rw [resume]
  unfold k_madeR
  change out.mem = σ.live at seen
  apply same
  exact And.intro (seeing seen) seen

theorem k_height_safe (w : Params) (z : Fence τ) (x : Token τ) (h : Heap τ) (l : Rgn τ) (r : Rgn τ) (base : Ptr τ) (d : Nat) :
    Return (τ:=τ) (.height w z x h l r base d) := by
  intro σ out ok seen
  rw [resume]
  unfold k_height
  change h = σ.live at ok
  apply same
  exact And.intro ok True.intro

theorem k_makeNode_safe (x : Token τ) (l : Rgn τ) (r : Rgn τ) (d : Nat) :
    Return (τ:=τ) (.makeNode x l r d) := by
  intro σ out ok seen
  rw [resume]
  unfold k_makeNode
  change out.mem = σ.live at seen
  exact ⟨_,(parent_tail out.mem x out.value.out l r).shift rfl seen,rfl⟩

theorem k_newHeight_safe (w : Params) (z : Fence τ) (x : Token τ) (h : Heap τ) (a : Two τ) (base : Ptr τ) (l : Rgn τ) (r : Rgn τ) (y : Point τ) (size : Nat) :
    Return (τ:=τ) (.newHeight w z x h a base l r y size) := by
  intro σ out ok seen
  rw [resume]
  unfold k_newHeight
  change h = σ.live at ok
  apply same
  exact And.intro ok True.intro

theorem k_repaired_safe (x : Token τ) (l : Rgn τ) (r : Rgn τ) (y : Point τ) (size : Nat) :
    Return (τ:=τ) (.repaired x l r y size) := by
  intro σ out ok seen
  rw [resume]
  unfold k_repaired
  change out.mem = σ.live at seen
  exact ⟨_,(parent_tail out.mem x out.value.out l r).shift rfl seen,rfl⟩

theorem k_editL_safe (h : Heap τ) (w : Params) (z : Fence τ) (x : Token τ) (old : Rgn τ) (s : Base τ) (right : Rgn τ) :
    Return (τ:=τ) (.editL h w z x old s right) := by
  intro σ out ok seen
  rw [resume]
  unfold k_editL
  change Sees σ h at ok
  change out.mem = σ.live at seen
  apply same
  exact And.intro ok seen

theorem k_editPoint_safe (w : Params) (z : Fence τ) (x : Token τ) (h : Heap τ) (old : Rgn τ) (s : Base τ) (l : Rgn τ) (r : Rgn τ) (d : Nat) :
    Return (τ:=τ) (.editPoint w z x h old s l r d) := by
  intro σ out ok seen
  rw [resume]
  unfold k_editPoint
  change h = σ.live at ok
  apply same
  exact ok

theorem k_editR_safe (w : Params) (z : Fence τ) (x : Token τ) (old : Rgn τ) (s : Base τ) (left : Rgn τ) :
    Return (τ:=τ) (.editR w z x old s left) := by
  intro σ out ok seen
  rw [resume]
  unfold k_editR
  change out.mem = σ.live at seen
  apply same
  exact seen

theorem k_rebuild_safe (w : Params) (z : Fence τ) (t : Tree τ) (h : Heap τ) (s : Base τ) :
    Return (τ:=τ) (.rebuild w z t h s) := by
  intro σ out ok seen
  rw [resume]
  unfold k_rebuild
  change h = σ.live at ok
  apply same
  exact ok

theorem k_moveL_safe (x : Token τ) (old : Two τ) (right : Rgn τ) :
    Return (τ:=τ) (.moveL x old right) := by
  intro σ out ok seen
  rw [resume]
  unfold k_moveL
  change out.mem = σ.live at seen
  exact ⟨_,(parent_tail out.mem x old out.value.out right).shift rfl seen,rfl⟩

theorem k_moveR_safe (x : Token τ) (old : Two τ) (left : Rgn τ) :
    Return (τ:=τ) (.moveR x old left) := by
  intro σ out ok seen
  rw [resume]
  unfold k_moveR
  change out.mem = σ.live at seen
  exact ⟨_,(parent_tail out.mem x old left out.value.out).shift rfl seen,rfl⟩

theorem k_sweepL_safe (g : Heap τ) (x : Token τ) (r : Tree τ) (old : Two τ) (rest : Rgn τ) (base : Ptr τ) (s : Base τ) :
    Return (τ:=τ) (.sweepL g x r old rest base s) := by
  intro σ out ok seen
  rw [resume]
  unfold k_sweepL
  change Sees σ g at ok
  change out.mem = σ.live at seen
  apply same
  exact And.intro (And.intro ok seen) ok

theorem k_sweepR_safe (g : Heap τ) (x : Token τ) (old : Two τ) (base : Ptr τ) (left : Rgn τ) (d : Nat) :
    Return (τ:=τ) (.sweepR g x old base left d) := by
  intro σ out ok seen
  rw [resume]
  unfold k_sweepR
  change Sees σ g at ok
  change out.mem = σ.live at seen
  apply same
  exact And.intro (And.intro ok seen) True.intro

end Storage
end Engine
end Interval.Live
