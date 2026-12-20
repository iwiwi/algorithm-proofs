module

public import Interval.BankHost

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Storage

theorem op_stage_safe (w : Params) (h : Heap τ) (s : Ctl τ) (e : Edit τ.T) :
    Entry (τ:=τ) (.stage w h s e) := by
  intro σ ok
  rw [dispatch]
  unfold op_stage
  change h = σ.live at ok
  apply same
  repeat' split
  all_goals exact And.intro True.intro ok

theorem op_build_safe (w : Params) (xs : Jobs τ) :
    Entry (τ:=τ) (.build w xs) := by
  intro σ ok
  rw [dispatch]
  unfold op_build
  change σ.live = [] at ok
  apply same
  exact And.intro True.intro ok

theorem op_reset_safe (w : Params) (g : Heap τ) (u : Ctl τ) :
    Entry (τ:=τ) (.reset w g u) := by
  intro σ ok
  rw [dispatch]
  unfold op_reset
  change Sees σ g ∧ σ.live = [] at ok
  apply same
  exact And.intro ok.1 ok.2

theorem op_refresh_safe (g : Heap τ) (u : Ctl τ) :
    Entry (τ:=τ) (.refresh g u) := by
  intro σ ok
  rw [dispatch]
  unfold op_refresh
  change Sees σ g ∧ σ.live = [] at ok
  apply same
  exact And.intro (And.intro ok.1 (Eq.symm ok.2)) True.intro

theorem op_width_safe (n : Nat) (d : Nat) :
    Entry (τ:=τ) (.width n d) := by
  intro σ ok
  rw [dispatch]
  unfold op_width
  apply same
  repeat' split
  all_goals first | exact True.intro | exact And.intro True.intro True.intro

theorem op_read_safe (h : Heap τ) (p : Ptr τ) :
    Entry (τ:=τ) (.read h p) := by
  intro σ ok
  rw [dispatch]
  unfold op_read
  change Sees σ h at ok
  apply same
  exact And.intro ok True.intro

theorem op_init_safe (w : Params) (xs : Jobs τ) :
    Entry (τ:=τ) (.init w xs) := by
  intro σ ok
  rw [dispatch]
  unfold op_init
  change σ.live = [] ∧ σ.cold = [] at ok
  apply same
  exact And.intro True.intro ok

theorem op_edit_safe (w : Params) (s : Phys.State τ) (e : Edit τ.T) :
    Entry (τ:=τ) (.edit w s e) := by
  intro σ ok
  rw [dispatch]
  unfold op_edit
  change s.mem = σ.live ∧ σ.cold = [] at ok
  apply same
  exact And.intro True.intro ok

theorem op_query_safe (s : Phys.State τ) :
    Entry (τ:=τ) (.query s) := by
  intro σ ok
  rw [dispatch]
  unfold op_query
  change Sees σ s.mem at ok
  apply same
  exact True.intro

theorem k_routed_safe (w : Params) (h : Heap τ) (p : Ptr τ) (i : J τ) :
    Return (τ:=τ) (.routed w h p i) := by
  intro σ out ok seen
  rw [resume]
  unfold k_routed
  change h = σ.live at ok
  apply same
  exact And.intro ok True.intro

theorem k_located_safe (w : Params) (h : Heap τ) (c : Ctl τ) :
    Return (τ:=τ) (.located w h c) := by
  intro σ out ok seen
  rw [resume]
  unfold k_located
  change h = σ.live at ok
  apply same
  repeat' split
  all_goals first | exact ok | exact And.intro True.intro ok

theorem k_removed_safe (w : Params) (t : Tree τ) (h : Heap τ) (p : Ptr τ) (i : J τ) :
    Return (τ:=τ) (.removed w t h p i) := by
  intro σ out ok seen
  rw [resume]
  unfold k_removed
  change h = σ.live at ok
  apply same
  exact And.intro ok True.intro

theorem k_ready_safe (w : Params) (t : Tree τ) (s : Slots τ) (xs : Jobs τ) (path : Path) :
    Return (τ:=τ) (.ready w t s xs path) := by
  intro σ out ok seen
  rw [resume]
  unfold k_ready
  change out.mem = σ.live at seen
  apply same
  exact And.intro seen True.intro

theorem k_final_safe (t : Tree τ) (s : Slots τ) (d : Nat) :
    Return (τ:=τ) (.final t s d) := by
  intro σ out ok seen
  rw [resume]
  unfold k_final
  change out.mem = σ.live at seen
  apply same
  exact seen

theorem k_setup_safe (w : Params) (xs : Jobs τ) :
    Return (τ:=τ) (.setup w xs) := by
  intro σ out ok seen
  rw [resume]
  unfold k_setup
  change σ.live = [] at ok
  apply same
  exact And.intro (Eq.symm ok) True.intro

theorem k_opened_safe (t : Tree τ) (s : Slots τ) (rank : Nat) :
    Return (τ:=τ) (.opened t s rank) := by
  intro σ out ok seen
  rw [resume]
  unfold k_opened
  change out.mem = σ.live at seen
  exact ⟨_,(save_tail out.mem rank out.value.out .nil).shift rfl seen,rfl⟩

theorem k_reset_safe (w : Params) :
    Return (τ:=τ) (.reset w) := by
  intro σ out ok seen
  rw [resume]
  unfold k_reset
  change σ.live = [] at ok
  apply same
  exact ok

theorem k_refresh_safe (t : Tree τ) (s : Slots τ) :
    Return (τ:=τ) (.refresh t s) := by
  intro σ out ok seen
  rw [resume]
  unfold k_refresh
  change out.mem = σ.live at seen
  apply same
  exact seen

theorem k_width_safe  :
    Return (τ:=τ) (.width) := by
  intro σ out ok seen
  rw [resume]
  unfold k_width
  apply same
  exact True.intro

theorem k_report_safe  :
    Return (τ:=τ) (.report) := by
  intro σ out ok seen
  rw [resume]
  unfold k_report
  apply same
  exact True.intro

theorem k_started_safe (w : Params) (xs : Jobs τ) :
    Return (τ:=τ) (.started w xs) := by
  intro σ out ok seen
  rw [resume]
  unfold k_started
  change σ.live = [] ∧ σ.cold = [] at ok
  apply same
  exact And.intro ok.1 ok.2

theorem k_staged_safe (w : Params) (s : Phys.State τ) (e : Edit τ.T) :
    Return (τ:=τ) (.staged w s e) := by
  intro σ out ok seen
  rw [resume]
  unfold k_staged
  change s.mem = σ.live ∧ σ.cold = [] at ok
  apply same
  exact And.intro ok.1 ok.2

theorem k_start_safe  :
    Return (τ:=τ) (.start) := by
  intro σ out ok seen
  rw [resume]
  unfold k_start
  change σ.cold = [] at ok
  change out.mem = σ.live at seen
  apply same
  exact And.intro (seeing seen) (And.intro seen (Eq.trans rfl (congrArg List.length ok.symm)))

theorem k_settle_safe (w : Params) (age : Nat) (seed : Nat) (delta : Nat) :
    Return (τ:=τ) (.settle w age seed delta) := by
  intro σ out ok seen
  rw [resume]
  unfold k_settle
  change σ.cold = [] at ok
  change out.mem = σ.live at seen
  have frozen : Sees (⟨σ.live,[]⟩ : Banks τ) out.mem := by
    rw [seen]
    exact sees_frozen _
  dsimp only
  split
  · split
    · exact same ⟨seeing seen,seen,by simp [ok]⟩
    · exact ⟨_,.freeze ok,⟨frozen,rfl⟩,congrArg List.length seen⟩
  · exact ⟨_,.freeze ok,⟨frozen,rfl⟩,congrArg List.length seen⟩

theorem k_install_safe (age : Nat) (dropped : Nat) (mid : Ctl τ) (retired : Bool) :
    Return (τ:=τ) (.install age dropped mid retired) := by
  intro σ out ok seen
  rw [resume]
  unfold k_install
  change dropped = σ.cold.length at ok
  change out.mem = σ.live at seen
  apply same
  exact And.intro (seeing seen) (And.intro seen ok)

theorem k_finish_safe (h : Heap τ) (c : Ctl τ) (age : Nat) (seed : Nat) (delta : Nat) (dropped : Nat) (mid : Ctl τ) (retired : Bool) :
    Return (τ:=τ) (.finish h c age seed delta dropped mid retired) := by
  intro σ out ok seen
  rw [resume]
  unfold k_finish
  change h = σ.live ∧ dropped = σ.cold.length at ok
  apply same
  exact ok

end Storage
end Engine
end Interval.Live
