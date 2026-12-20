module

public import Interval.BankRegion

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Storage

theorem op_owns_safe (h : Heap τ) (i : J τ) (t : Tree τ) (p : Ptr τ) :
    Entry (τ:=τ) (.owns h i t p) := by
  intro σ ok
  rw [dispatch]
  unfold op_owns
  change Sees σ h at ok
  apply same
  repeat' split
  all_goals first | exact True.intro | exact ok

theorem op_collect_safe (h : Heap τ) (n : Nat) (p : Ptr τ) :
    Entry (τ:=τ) (.collect h n p) := by
  intro σ ok
  rw [dispatch]
  unfold op_collect
  change Sees σ h at ok
  apply same
  repeat' split
  all_goals first | exact True.intro | exact And.intro ok ok

theorem op_reframe_safe (w : Params) (path : Path) (t : Tree τ) (h : Heap τ) (n : Nat) (p : Ptr τ) :
    Entry (τ:=τ) (.reframe w path t h n p) := by
  intro σ ok
  rw [dispatch]
  unfold op_reframe
  change h = σ.live at ok
  apply same
  repeat' split
  all_goals first | exact ok | exact And.intro ok True.intro

theorem op_evacuate_safe (t : Tree τ) (g : Heap τ) (h : Heap τ) (n : Nat) (p : Ptr τ) :
    Entry (τ:=τ) (.evacuate t g h n p) := by
  intro σ ok
  rw [dispatch]
  unfold op_evacuate
  change Sees σ g ∧ h = σ.live at ok
  apply same
  repeat' split
  all_goals first | exact ok.2 | exact And.intro ok ok.1

theorem op_pop_safe (w : Params) (t : Tree τ) (i : J τ) (h : Heap τ) (n : Nat) (p : Ptr τ) :
    Entry (τ:=τ) (.pop w t i h n p) := by
  intro σ ok
  rw [dispatch]
  unfold op_pop
  change h = σ.live at ok
  apply same
  repeat' split
  all_goals first | exact ok | exact And.intro (seeing ok) ok

theorem op_push_safe (w : Params) (t : Tree τ) (h : Heap τ) (r : Nat) (xs : Jobs τ) (p : Ptr τ) :
    Entry (τ:=τ) (.push w t h r xs p) := by
  intro σ ok
  rw [dispatch]
  unfold op_push
  change h = σ.live at ok
  apply same
  exact And.intro ok True.intro

theorem op_carry_safe (w : Params) (t : Tree τ) (h : Heap τ) (r : Nat) (xs : Jobs τ) (n : Nat) (p : Ptr τ) :
    Entry (τ:=τ) (.carry w t h r xs n p) := by
  intro σ ok
  rw [dispatch]
  unfold op_carry
  change h = σ.live at ok
  apply same
  repeat' split
  all_goals first | exact ok | exact And.intro (seeing ok) ok

theorem k_collected_safe (h : Heap τ) (n : Nat) (p : Ptr τ) :
    Return (τ:=τ) (.collected h n p) := by
  intro σ out ok seen
  rw [resume]
  unfold k_collected
  change Sees σ h at ok
  apply same
  exact And.intro ok True.intro

theorem k_reframed_safe (w : Params) (path : Path) (t : Tree τ) (rank : Nat) (old : Rgn τ) :
    Return (τ:=τ) (.reframed w path t rank old) := by
  intro σ out ok seen
  rw [resume]
  unfold k_reframed
  change out.mem = σ.live at seen
  apply same
  exact And.intro seen True.intro

theorem k_saved_safe (rank : Nat) (p : Ptr τ) (d : Nat) :
    Return (τ:=τ) (.saved rank p d) := by
  intro σ out ok seen
  rw [resume]
  unfold k_saved
  change out.mem = σ.live at seen
  exact ⟨_,(save_tail out.mem rank out.value.out p).shift rfl seen,rfl⟩

theorem k_evacuated_safe (g : Heap τ) (t : Tree τ) (rank : Nat) (old : Rgn τ) :
    Return (τ:=τ) (.evacuated g t rank old) := by
  intro σ out ok seen
  rw [resume]
  unfold k_evacuated
  change Sees σ g at ok
  change out.mem = σ.live at seen
  apply same
  exact And.intro (And.intro ok seen) True.intro

theorem k_found_safe (w : Params) (t : Tree τ) (i : J τ) (h : Heap τ) (n : Nat) (p : Ptr τ) (rank : Nat) (old : Rgn τ) :
    Return (τ:=τ) (.found w t i h n p rank old) := by
  intro σ out ok seen
  rw [resume]
  unfold k_found
  change h = σ.live at ok
  apply same
  repeat' split
  all_goals exact And.intro ok True.intro

theorem k_popped_safe (w : Params) (t : Tree τ) (i : J τ) (rank : Nat) (old : Rgn τ) :
    Return (τ:=τ) (.popped w t i rank old) := by
  intro σ out ok seen
  rw [resume]
  unfold k_popped
  change out.mem = σ.live at seen
  apply same
  exact And.intro seen True.intro

theorem k_updated_safe (rank : Nat) (p : Ptr τ) (d : Nat) :
    Return (τ:=τ) (.updated rank p d) := by
  intro σ out ok seen
  rw [resume]
  unfold k_updated
  change out.mem = σ.live at seen
  exact ⟨_,(save_tail out.mem rank out.value.out.1 p).shift rfl seen,rfl⟩

theorem k_carryJobs_safe (w : Params) (t : Tree τ) (h : Heap τ) (r : Nat) (xs : Jobs τ) (n : Nat) (p : Ptr τ) :
    Return (τ:=τ) (.carryJobs w t h r xs n p) := by
  intro σ out ok seen
  rw [resume]
  unfold k_carryJobs
  change h = σ.live at ok
  apply same
  exact And.intro True.intro ok

theorem k_carryNext_safe (w : Params) (t : Tree τ) (h : Heap τ) (r : Nat) (n : Nat) (p : Ptr τ) :
    Return (τ:=τ) (.carryNext w t h r n p) := by
  intro σ out ok seen
  rw [resume]
  unfold k_carryNext
  change h = σ.live at ok
  apply same
  exact ok

end Storage
end Engine
end Interval.Live
