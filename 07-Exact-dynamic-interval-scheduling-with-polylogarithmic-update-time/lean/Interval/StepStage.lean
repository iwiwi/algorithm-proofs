module

public import Interval.StepInsert

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

theorem add_ok (w : Params) (h : Heap τ) (s : Ctl τ) (i : J τ) (bal : s.tree.balanced) :
    let z := Phys.adding w h s i
    Fires (.stage w h s (.put i)) (erase z) (224*z.code.time) (96*z.code.high) := by
  obtain ⟨len,rt⟩ := route_ok w bal s.slots i
  simp only [Phys.adding,Phys.completing]
  enter_step
  rw [dispatch,op_stage]
  refine invoke rt ?_ (by arith_step) (by arith_step)
  rw [resume,k_routed]
  refine invoke (reframe_ok ..) ?_ (by arith_step) (by arith_step)
  simp only [resume,k_ready,erase]
  refine invoke (carry_ok ..) ?_ (by arith_step) (by arith_step)
  rw [resume,k_final]
  stop_step

theorem del_ok (w : Params) (h : Heap τ) (s : Ctl τ) (k : Nat) :
    let z := Phys.removing w h s k
    Fires (.stage w h s (.del k)) (erase z) (224*z.code.time) (96*z.code.high) := by
  simp only [Phys.removing,Phys.completing]
  cases e : (Eval.lookup s.slots w.w k).value <;> enter_step <;> rw [dispatch,op_stage] <;>
    refine invoke (lookup_ok ..) ?_ (by arith_step) (by arith_step) <;>
    simp only [resume,k_located,e]
  · stop_step
  · refine invoke (assign_ok ..) ?_ (by arith_step) (by arith_step)
    rw [resume,k_removed]
    refine invoke (pop_ok ..) ?_ (by arith_step) (by arith_step)
    simp only [resume,k_ready,erase]
    refine invoke (carry_ok ..) ?_ (by arith_step) (by arith_step)
    rw [resume,k_final]
    stop_step

theorem stage_ok (w : Params) (h : Heap τ) (s : Ctl τ) (e : Edit τ.T) (bal : s.tree.balanced) :
    let z := Phys.staging w h s e
    Fires (.stage w h s e) (erase z) (224*z.code.time) (96*z.code.high) := by
  cases e with
  | put i => exact add_ok w h s i bal
  | del k => exact del_ok w h s k

end Engine
end Interval.Live
