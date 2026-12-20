module

public import Interval.CensusHost

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Census

theorem op_stage_move (w : Params) (h : Heap τ) (s : Ctl τ) (e : Edit τ.T) :
    Move (request (τ:=τ) (.stage w h s e)) (head (op_stage (τ:=τ) w h s e)) 0 := by
  cases e with
  | put i => exact same _
  | del k => exact copy _ _

theorem op_build_move (w : Params) (xs : Jobs τ) :
    Move (request (τ:=τ) (.build w xs)) (head (op_build (τ:=τ) w xs)) 0 := by
  unfold op_build
  all_goals exact same (blank τ)

theorem op_reset_move (w : Params) (g : Heap τ) (u : Ctl τ) :
    Move (request (τ:=τ) (.reset w g u)) (head (op_reset (τ:=τ) w g u)) 0 := by
  exact release _ _

theorem op_refresh_move (g : Heap τ) (u : Ctl τ) :
    Move (request (τ:=τ) (.refresh g u)) (head (op_refresh (τ:=τ) g u)) 0 := by
  unfold op_refresh
  census_step

theorem op_width_move (n : Nat) (d : Nat) :
    Move (request (τ:=τ) (.width n d)) (head (op_width (τ:=τ) n d)) 0 := by
  unfold op_width
  repeat' split
  all_goals exact same (blank τ)

theorem op_read_move (h : Heap τ) (p : Ptr τ) :
    Move (request (τ:=τ) (.read h p)) (head (op_read (τ:=τ) h p)) 0 := by
  unfold op_read
  all_goals exact same (blank τ)

theorem op_init_move (w : Params) (xs : Jobs τ) :
    Move (request (τ:=τ) (.init w xs)) (head (op_init (τ:=τ) w xs)) 0 := by
  unfold op_init
  all_goals exact same (blank τ)

theorem op_edit_move (w : Params) (s : Phys.State τ) (e : Edit τ.T) :
    Move (request (τ:=τ) (.edit w s e)) (head (op_edit (τ:=τ) w s e)) 0 := by
  unfold op_edit
  census_step

theorem op_query_move (s : Phys.State τ) :
    Move (request (τ:=τ) (.query s)) (head (op_query (τ:=τ) s)) 0 := by
  exact doneQuery _ _

theorem k_routed_move (w : Params) (h : Heap τ) (p : Ptr τ) (i : J τ) (out : Payload τ .routed) :
    Move ((result (τ:=τ) .routed out).plus (frame (.routed w h p i))) (head (k_routed (τ:=τ) w h p i out)) 0 := by
  unfold k_routed
  census_step

theorem k_located_move (w : Params) (h : Heap τ) (c : Ctl τ) (out : Payload τ .item) :
    Move ((result (τ:=τ) .item out).plus (frame (.located w h c))) (head (k_located (τ:=τ) w h c out)) 0 := by
  cases out with
  | none => exact give _ _
  | some i => exact same _

theorem k_removed_move (w : Params) (t : Tree τ) (h : Heap τ) (p : Ptr τ) (i : J τ) (out : Payload τ .slots) :
    Move ((result (τ:=τ) .slots out).plus (frame (.removed w t h p i))) (head (k_removed (τ:=τ) w t h p i out)) 0 := by
  unfold k_removed
  census_step

theorem k_ready_move (w : Params) (t : Tree τ) (s : Slots τ) (xs : Jobs τ) (path : Path) (out : Payload τ .stack) :
    Move ((result (τ:=τ) .stack out).plus (frame (.ready w t s xs path))) (head (k_ready (τ:=τ) w t s xs path out)) 0 := by
  unfold k_ready
  census_step

theorem k_final_move (t : Tree τ) (s : Slots τ) (d : Nat) (out : Payload τ .stack) :
    Move ((result (τ:=τ) .stack out).plus (frame (.final t s d))) (head (k_final (τ:=τ) t s d out)) 0 := by
  exact give _ _

theorem k_setup_move (w : Params) (xs : Jobs τ) (out : Payload τ .setup) :
    Move ((result (τ:=τ) .setup out).plus (frame (.setup w xs))) (head (k_setup (τ:=τ) w xs out)) 0 := by
  unfold k_setup
  census_step

theorem k_opened_move (t : Tree τ) (s : Slots τ) (rank : Nat) (out : Payload τ .region) :
    Move ((result (τ:=τ) .region out).plus (frame (.opened t s rank))) (head (k_opened (τ:=τ) t s rank out)) 0 := by
  exact give _ _

theorem k_reset_move (w : Params) (out : Payload τ .jobs) :
    Move ((result (τ:=τ) .jobs out).plus (frame (.reset w))) (head (k_reset (τ:=τ) w out)) 0 := by
  unfold k_reset
  all_goals exact same (blank τ)

theorem k_refresh_move (t : Tree τ) (s : Slots τ) (out : Payload τ .stack) :
    Move ((result (τ:=τ) .stack out).plus (frame (.refresh t s))) (head (k_refresh (τ:=τ) t s out)) 0 := by
  unfold k_refresh
  census_step

theorem k_width_move (out : Payload τ .depth) :
    Move ((result (τ:=τ) .depth out).plus (frame (.width))) (head (k_width (τ:=τ) out)) 0 := by
  unfold k_width
  all_goals exact same (blank τ)

theorem k_report_move (out : Payload τ .value) :
    Move ((result (τ:=τ) .value out).plus (frame (.report))) (head (k_report (τ:=τ) out)) 0 := by
  unfold k_report
  all_goals exact same (blank τ)

theorem k_started_move (w : Params) (xs : Jobs τ) (out : Payload τ .depth) :
    Move ((result (τ:=τ) .depth out).plus (frame (.started w xs))) (head (k_started (τ:=τ) w xs out)) 0 := by
  exact openCall

theorem k_staged_move (w : Params) (s : Phys.State τ) (e : Edit τ.T) (out : Payload τ .depth) :
    Move ((result (τ:=τ) .depth out).plus (frame (.staged w s e))) (head (k_staged (τ:=τ) w s e out)) 0 := by
  exact startCall _ _

theorem k_start_move (out : Payload τ .operation) :
    Move ((result (τ:=τ) .operation out).plus (frame (.start))) (head (k_start (τ:=τ) out)) 0 := by
  exact duplicate _ _

theorem k_settle_move (w : Params) (age : Nat) (seed : Nat) (delta : Nat) (out : Payload τ .operation) :
    Move ((result (τ:=τ) .operation out).plus (frame (.settle w age seed delta))) (head (k_settle (τ:=τ) w age seed delta out)) 0 := by
  rw [k_settle]
  split
  · split <;> exact duplicate _ _
  · exact abandon _ _

theorem k_install_move (age : Nat) (dropped : Nat) (mid : Ctl τ) (retired : Bool) (out : Payload τ .operation) :
    Move ((result (τ:=τ) .operation out).plus (frame (.install age dropped mid retired))) (head (k_install (τ:=τ) age dropped mid retired out)) 0 := by
  unfold k_install
  census_step

theorem k_finish_move (h : Heap τ) (c : Ctl τ) (age : Nat) (seed : Nat) (delta : Nat) (dropped : Nat) (mid : Ctl τ) (retired : Bool) (out : Payload τ .number) :
    Move ((result (τ:=τ) .number out).plus (frame (.finish h c age seed delta dropped mid retired))) (head (k_finish (τ:=τ) h c age seed delta dropped mid retired out)) 0 := by
  unfold k_finish
  census_step


end Census
end Engine
end Interval.Live
