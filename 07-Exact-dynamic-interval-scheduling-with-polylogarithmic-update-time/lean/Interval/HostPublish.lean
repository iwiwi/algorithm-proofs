module

public import Interval.HostRoute

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Host

theorem op_stage_ok (w : Params) (h : Heap τ) (s : Ctl τ) (e : Edit τ.T) (ok : ready (τ:=τ) (.stage w h s e)) :
    Starts (τ:=τ) (.stage w h s e) := by
  apply openReq
  rw [dispatch]
  unfold op_stage
  change s.tree.balanced ∧ Shape w.w s.slots at ok
  cases e with
  | put i => exact ⟨unchanged _,ok,fun _ _ _ _ => True.intro⟩
  | del k =>
    refine ⟨sameLoad ?_ (Nat.zero_le _),True.intro,fun _ _ _ _ => ok.2⟩
    exact (Nat.zero_add (Phys.host s)).symm

theorem op_build_ok (w : Params) (xs : Jobs τ) :
    Starts (τ:=τ) (.build w xs) := by
  apply openReq
  rw [dispatch]
  unfold op_build
  host_flat

theorem op_reset_ok (w : Params) (g : Heap τ) (u : Ctl τ) :
    Starts (τ:=τ) (.reset w g u) := by
  apply openReq
  rw [dispatch]
  unfold op_reset
  host_flat

theorem op_refresh_ok (g : Heap τ) (u : Ctl τ) :
    Starts (τ:=τ) (.refresh g u) := by
  apply openReq
  rw [dispatch]
  unfold op_refresh
  refine ⟨sameLoad ?_ (Nat.le_refl _),True.intro,fun _ _ _ _ => True.intro⟩
  exact (Nat.zero_add (Phys.host u)).symm

theorem op_width_ok (n : Nat) (d : Nat) :
    Starts (τ:=τ) (.width n d) := by
  apply openReq
  rw [dispatch]
  unfold op_width
  repeat' split
  host_flat

theorem op_read_ok (h : Heap τ) (p : Ptr τ) :
    Starts (τ:=τ) (.read h p) := by
  apply openReq
  rw [dispatch]
  unfold op_read
  host_flat

theorem op_init_ok (w : Params) (xs : Jobs τ) :
    Starts (τ:=τ) (.init w xs) := by
  apply openReq
  rw [dispatch]
  unfold op_init
  host_flat

theorem op_edit_ok (w : Params) (s : Phys.State τ) (e : Edit τ.T) (ok : ready (τ:=τ) (.edit w s e)) :
    Starts (τ:=τ) (.edit w s e) := by
  apply openReq
  rw [dispatch]
  unfold op_edit
  change s.ctl.tree.balanced ∧ Shape (effective w).w s.ctl.slots at ok
  refine ⟨sameLoad ?_ ?_,True.intro,?_⟩
  · exact (Nat.zero_add (Phys.host s.ctl)).symm
  · exact Nat.le_of_eq (Nat.zero_add (vertices s.ctl.tree))
  · intro v n h r
    change s.ctl.tree.balanced ∧ Shape (parameters w v).w s.ctl.slots
    rw [adjusted w r]
    exact ok

theorem op_query_ok (s : Phys.State τ) :
    Starts (τ:=τ) (.query s) := by
  apply openReq
  rw [dispatch]
  unfold op_query
  host_flat

theorem k_routed_ok (w : Params) (h : Heap τ) (p : Ptr τ) (i : J τ) (out : Payload τ .routed) :
    Returns (τ:=τ) (.routed w h p i) out := by
  apply resumeAt
  rw [resume]
  unfold k_routed
  refine ⟨sameLoad ?_ (Nat.le_refl _),True.intro,fun _ _ _ _ => True.intro⟩
  exact (Nat.zero_add (vertices out.1+nodes out.2.2)).symm

theorem k_located_ok (w : Params) (h : Heap τ) (c : Ctl τ) (out : Payload τ .item) (ok : expects (τ:=τ) (.located w h c) out) :
    Returns (τ:=τ) (.located w h c) out := by
  apply resumeAt
  rw [resume]
  unfold k_located
  change Shape w.w c.slots at ok
  cases out with
  | none =>
    refine ⟨sameLoad ?_ (Nat.le_refl _),True.intro⟩
    exact Nat.zero_add (Phys.host c)
  | some i =>
    refine ⟨sameLoad ?_ (Nat.le_refl _),ok,fun _ _ _ _ => True.intro⟩
    change 0+(vertices c.tree+nodes c.slots) = nodes c.slots+vertices c.tree
    omega

theorem k_removed_ok (w : Params) (t : Tree τ) (h : Heap τ) (p : Ptr τ) (i : J τ) (out : Payload τ .slots) :
    Returns (τ:=τ) (.removed w t h p i) out := by
  apply resumeAt
  rw [resume]
  unfold k_removed
  refine ⟨sameLoad ?_ (Nat.le_refl _),True.intro,fun _ _ _ _ => True.intro⟩
  change nodes out+vertices t = 0+(vertices t+nodes out)
  omega

theorem k_ready_ok (w : Params) (t : Tree τ) (s : Slots τ) (xs : Jobs τ) (path : Path) (out : Payload τ .stack) :
    Returns (τ:=τ) (.ready w t s xs path) out := by
  apply resumeAt
  rw [resume]
  unfold k_ready
  exact ⟨unchanged _,True.intro,fun _ _ _ _ => True.intro⟩

theorem k_final_ok (t : Tree τ) (s : Slots τ) (d : Nat) (out : Payload τ .stack) :
    Returns (τ:=τ) (.final t s d) out := by
  apply resumeAt
  rw [resume]
  unfold k_final
  refine ⟨sameLoad ?_ (Nat.le_refl _),True.intro⟩
  exact Nat.zero_add (vertices t+nodes s)

theorem k_setup_ok (w : Params) (xs : Jobs τ) (out : Payload τ .setup) :
    Returns (τ:=τ) (.setup w xs) out := by
  apply resumeAt
  rw [resume]
  unfold k_setup
  refine ⟨sameLoad ?_ (Nat.le_refl _),True.intro,fun _ _ _ _ => True.intro⟩
  exact (Nat.zero_add (vertices out.1+nodes out.2)).symm

theorem k_opened_ok (t : Tree τ) (s : Slots τ) (rank : Nat) (out : Payload τ .region) :
    Returns (τ:=τ) (.opened t s rank) out := by
  apply resumeAt
  rw [resume]
  unfold k_opened
  refine ⟨sameLoad ?_ (Nat.le_refl _),True.intro⟩
  exact Nat.zero_add (vertices t+nodes s)

theorem k_reset_ok (w : Params) (out : Payload τ .jobs) :
    Returns (τ:=τ) (.reset w) out := by
  apply resumeAt
  rw [resume]
  unfold k_reset
  host_flat

theorem k_refresh_ok (t : Tree τ) (s : Slots τ) (out : Payload τ .stack) :
    Returns (τ:=τ) (.refresh t s) out := by
  apply resumeAt
  rw [resume]
  unfold k_refresh
  refine ⟨sameLoad ?_ (Nat.le_refl _),True.intro⟩
  exact Nat.zero_add (vertices t+nodes s)

theorem k_width_ok (out : Payload τ .depth) :
    Returns (τ:=τ) (.width) out := by
  apply resumeAt
  rw [resume]
  unfold k_width
  host_flat

theorem k_report_ok (out : Payload τ .value) :
    Returns (τ:=τ) (.report) out := by
  apply resumeAt
  rw [resume]
  unfold k_report
  host_flat

theorem k_started_ok (w : Params) (xs : Jobs τ) (out : Payload τ .depth) :
    Returns (τ:=τ) (.started w xs) out := by
  apply resumeAt
  rw [resume]
  unfold k_started
  host_flat

theorem k_staged_ok (w : Params) (s : Phys.State τ) (e : Edit τ.T) (out : Payload τ .depth) (ok : expects (τ:=τ) (.staged w s e) out) :
    Returns (τ:=τ) (.staged w s e) out := by
  apply resumeAt
  rw [resume]
  unfold k_staged
  refine ⟨sameLoad ?_ ?_,ok,fun _ _ _ _ => True.intro⟩
  · exact Nat.zero_add (Phys.host s.ctl)
  · exact Nat.le_of_eq (Nat.zero_add (vertices s.ctl.tree)).symm

theorem k_start_ok (out : Payload τ .operation) :
    Returns (τ:=τ) (.start) out := by
  apply resumeAt
  rw [resume]
  unfold k_start
  refine ⟨sameLoad ?_ (Nat.le_refl _),True.intro,fun _ _ _ _ => True.intro⟩
  exact (Nat.zero_add (Phys.host out.value.out)).symm

theorem k_settle_ok (w : Params) (age : Nat) (seed : Nat) (delta : Nat) (out : Payload τ .operation) :
    Returns (τ:=τ) (.settle w age seed delta) out := by
  apply resumeAt
  rw [resume]
  unfold k_settle
  dsimp only
  split
  · split
    · refine ⟨sameLoad ?_ (Nat.le_refl _),True.intro,fun _ _ _ _ => True.intro⟩
      exact (Nat.zero_add (Phys.host out.value.out)).symm
    · exact ⟨unchanged _,True.intro,fun _ _ _ _ => True.intro⟩
  · refine ⟨sameLoad ?_ (Nat.le_refl _),True.intro,fun _ _ _ _ => True.intro⟩
    exact (Nat.zero_add (Phys.host out.value.out)).symm

theorem k_install_ok (age : Nat) (dropped : Nat) (mid : Ctl τ) (retired : Bool) (out : Payload τ .operation) :
    Returns (τ:=τ) (.install age dropped mid retired) out := by
  apply resumeAt
  rw [resume]
  unfold k_install
  refine ⟨sameLoad ?_ (Nat.le_refl _),True.intro,fun _ _ _ _ => True.intro⟩
  exact (Nat.zero_add (Phys.host out.value.out+(if retired then Phys.host mid else 0))).symm

theorem k_finish_ok (h : Heap τ) (c : Ctl τ) (age : Nat) (seed : Nat) (delta : Nat) (dropped : Nat) (mid : Ctl τ) (retired : Bool) (out : Payload τ .number) :
    Returns (τ:=τ) (.finish h c age seed delta dropped mid retired) out := by
  apply resumeAt
  rw [resume]
  unfold k_finish
  refine ⟨sameLoad ?_ (Nat.le_refl _),True.intro⟩
  exact Nat.zero_add (Phys.host c+(if retired then Phys.host mid else 0))

end Host
end Engine
end Interval.Live
