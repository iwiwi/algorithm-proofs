module

public import Interval.StepStage

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

theorem build_ok (w : Params) (xs : Jobs τ) :
    let z := Phys.opening w xs
    Fires (.build w xs) (erase z) (192*z.code.time) (96*z.code.high) := by
  simp only [Phys.opening]
  enter_step
  rw [dispatch,op_build]
  refine invoke (setup_ok ..).2 ?_ (by arith_step) (by arith_step)
  rw [resume,k_setup]
  refine invoke (construct_ok ..) ?_ (by arith_step) (by arith_step)
  rw [resume,k_opened]
  stop_step

theorem reset_ok (w : Params) (g : Heap τ) (u : Ctl τ) :
    let z := Phys.resetting w g u
    Fires (.reset w g u) (erase z) (192*z.code.time) (96*z.code.high) := by
  simp only [Phys.resetting]
  enter_step
  rw [dispatch,op_reset]
  refine invoke (collect_ok ..).2 ?_ (by arith_step) (by arith_step)
  rw [resume,k_reset]
  exact jump (build_ok ..) (by arith_step) (by arith_step)

theorem refresh_ok (g : Heap τ) (u : Ctl τ) :
    let z := Phys.refreshing g u
    Fires (.refresh g u) (erase z) (192*z.code.time+4) (80*z.code.high+1) := by
  simp only [Phys.refreshing]
  enter_step
  rw [dispatch,op_refresh]
  refine invoke (evacuate_ok ..) ?_ (by arith_step) (by arith_step)
  rw [resume,k_refresh]
  stop_step

theorem read_ok (h : Heap τ) (p : Ptr τ) :
    let z := Phys.readCount h p
    Fires (.read h p) z.value (4*z.code.time+8) 3 := by
  simp only [Phys.readCount]
  enter_step
  rw [dispatch,op_read]
  refine invoke (observe_ok ..) ?_ (by arith_step) (by arith_step)
  rw [resume,k_report]
  stop_step

theorem width_ok (n d : Nat) :
    let z := Eval.width n d
    Fires (.width (τ:=τ) n d) z.value (4*z.code.time) (2*z.code.high) := by
  induction d generalizing n with
  | zero =>
    rw [Eval.width]
    enter_step
    rw [dispatch,op_width]
    stop_step
  | succ d ih =>
    rw [Eval.width]
    split
    next zero =>
      enter_step
      simp only [dispatch,op_width,zero,ite_true]
      stop_step
    next pos =>
      enter_step
      simp only [dispatch,op_width,ite_eq_right pos]
      refine invoke (ih _) ?_ (by arith_step) (by arith_step)
      rw [resume,k_width]
      stop_step

theorem parameters_ok (w : Params) :
    parameters w (Eval.width w.n w.w).value = (Eval.param w).value := by
  have le : w.n ≤ 2^(Eval.width w.n w.w).value := (Eval.param w).value.fits
  rw [parameters,dite_eq_left le]
  rfl

end Engine
end Interval.Live
