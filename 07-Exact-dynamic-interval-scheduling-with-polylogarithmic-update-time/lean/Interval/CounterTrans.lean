module

public import Interval.CounterHost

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

theorem op_stage_ok (w : Params) (h : Heap τ) (s : Ctl τ) (e : Edit τ.T) :
    Start (τ:=τ) (.stage w h s e) := by
  unfold Start
  rw [dispatch]
  unfold op_stage
  repeat' split
  counter_close

theorem op_build_ok (w : Params) (xs : Jobs τ) :
    Start (τ:=τ) (.build w xs) := by
  unfold Start
  rw [dispatch]
  unfold op_build
  counter_close

theorem op_reset_ok (w : Params) (g : Heap τ) (u : Ctl τ) :
    Start (τ:=τ) (.reset w g u) := by
  unfold Start
  rw [dispatch]
  unfold op_reset
  counter_close

theorem op_refresh_ok (g : Heap τ) (u : Ctl τ) :
    Start (τ:=τ) (.refresh g u) := by
  unfold Start
  rw [dispatch]
  unfold op_refresh
  counter_close

theorem op_width_ok (n : Nat) (d : Nat) :
    Start (τ:=τ) (.width n d) := by
  unfold Start
  rw [dispatch]
  unfold op_width
  repeat' split
  counter_close

theorem op_read_ok (h : Heap τ) (p : Ptr τ) :
    Start (τ:=τ) (.read h p) := by
  unfold Start
  rw [dispatch]
  unfold op_read
  counter_close

theorem op_init_ok (w : Params) (xs : Jobs τ) :
    Start (τ:=τ) (.init w xs) := by
  unfold Start
  rw [dispatch]
  unfold op_init
  counter_close

theorem op_edit_ok (w : Params) (s : Phys.State τ) (e : Edit τ.T) :
    Start (τ:=τ) (.edit w s e) := by
  unfold Start
  rw [dispatch]
  unfold op_edit
  counter_close

theorem op_query_ok (s : Phys.State τ) :
    Start (τ:=τ) (.query s) := by
  unfold Start
  rw [dispatch]
  unfold op_query
  counter_close

theorem k_routed_ok (w : Params) (h : Heap τ) (p : Ptr τ) (i : J τ) (out : Payload τ .routed) :
    Finish (τ:=τ) (.routed w h p i) out := by
  unfold Finish
  rw [resume]
  unfold k_routed
  counter_close

theorem k_located_ok (w : Params) (h : Heap τ) (c : Ctl τ) (out : Payload τ .item) :
    Finish (τ:=τ) (.located w h c) out := by
  unfold Finish
  rw [resume]
  unfold k_located
  repeat' split
  counter_close

theorem k_removed_ok (w : Params) (t : Tree τ) (h : Heap τ) (p : Ptr τ) (i : J τ) (out : Payload τ .slots) :
    Finish (τ:=τ) (.removed w t h p i) out := by
  unfold Finish
  rw [resume]
  unfold k_removed
  counter_close

theorem k_ready_ok (w : Params) (t : Tree τ) (s : Slots τ) (xs : Jobs τ) (path : Path) (out : Payload τ .stack) :
    Finish (τ:=τ) (.ready w t s xs path) out := by
  unfold Finish
  rw [resume]
  unfold k_ready
  counter_close

theorem k_final_ok (t : Tree τ) (s : Slots τ) (d : Nat) (out : Payload τ .stack) :
    Finish (τ:=τ) (.final t s d) out := by
  unfold Finish
  rw [resume]
  unfold k_final
  counter_close

theorem k_setup_ok (w : Params) (xs : Jobs τ) (out : Payload τ .setup) :
    Finish (τ:=τ) (.setup w xs) out := by
  unfold Finish
  rw [resume]
  unfold k_setup
  counter_close

theorem k_opened_ok (t : Tree τ) (s : Slots τ) (rank : Nat) (out : Payload τ .region) :
    Finish (τ:=τ) (.opened t s rank) out := by
  unfold Finish
  rw [resume]
  unfold k_opened
  counter_close

theorem k_reset_ok (w : Params) (out : Payload τ .jobs) :
    Finish (τ:=τ) (.reset w) out := by
  unfold Finish
  rw [resume]
  unfold k_reset
  counter_close

theorem k_refresh_ok (t : Tree τ) (s : Slots τ) (out : Payload τ .stack) :
    Finish (τ:=τ) (.refresh t s) out := by
  unfold Finish
  rw [resume]
  unfold k_refresh
  counter_close

theorem k_width_ok (out : Payload τ .depth) :
    Finish (τ:=τ) (.width) out := by
  unfold Finish
  rw [resume]
  unfold k_width
  counter_close

theorem k_report_ok (out : Payload τ .value) :
    Finish (τ:=τ) (.report) out := by
  unfold Finish
  rw [resume]
  unfold k_report
  counter_close

theorem k_started_ok (w : Params) (xs : Jobs τ) (out : Payload τ .depth) :
    Finish (τ:=τ) (.started w xs) out := by
  unfold Finish
  rw [resume]
  unfold k_started
  counter_close

theorem k_staged_ok (w : Params) (s : Phys.State τ) (e : Edit τ.T) (out : Payload τ .depth) :
    Finish (τ:=τ) (.staged w s e) out := by
  unfold Finish
  rw [resume]
  unfold k_staged
  counter_close

theorem k_start_ok (out : Payload τ .operation) :
    Finish (τ:=τ) (.start) out := by
  unfold Finish
  rw [resume]
  unfold k_start
  counter_close

theorem k_settle_ok (w : Params) (age : Nat) (seed : Nat) (delta : Nat) (out : Payload τ .operation) :
    Finish (τ:=τ) (.settle w age seed delta) out := by
  unfold Finish
  rw [resume]
  unfold k_settle
  try dsimp only
  repeat' split
  counter_close

theorem k_install_ok (age : Nat) (dropped : Nat) (mid : Ctl τ) (retired : Bool) (out : Payload τ .operation) :
    Finish (τ:=τ) (.install age dropped mid retired) out := by
  unfold Finish
  rw [resume]
  unfold k_install
  counter_close

theorem k_finish_ok (h : Heap τ) (c : Ctl τ) (age : Nat) (seed : Nat) (delta : Nat) (dropped : Nat) (mid : Ctl τ) (retired : Bool) (out : Payload τ .number) :
    Finish (τ:=τ) (.finish h c age seed delta dropped mid retired) out := by
  unfold Finish
  rw [resume]
  unfold k_finish
  counter_close

end Counter
end Registers
end Engine
end Interval.Live
