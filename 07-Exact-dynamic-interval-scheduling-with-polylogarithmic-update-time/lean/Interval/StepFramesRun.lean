module

public import Interval.StepOwners

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

theorem reframe_ok (w : Params) (path : Path) (t : Tree τ) (h : Heap τ) (n : Nat) (p : Ptr τ) :
    let z := Phys.reframing w path t h n p
    Fires (.reframe w path t h n p) (erase z) (192*z.code.time) (80*z.code.high) := by
  induction n generalizing p with
  | zero =>
    rw [Phys.reframing]
    enter_step
    rw [dispatch,op_reframe]
    stop_step
  | succ n ih =>
    rw [Phys.reframing]
    cases e : Phys.peekF h p with
    | none =>
      enter_step
      simp only [dispatch,op_reframe,e]
      stop_step
    | some b =>
      enter_step
      simp only [dispatch,op_reframe,e]
      refine invoke (ih _) ?_ (by arith_step) (by arith_step)
      simp only [resume,k_reframed,erase]
      refine invoke (move_ok ..) ?_ (by arith_step) (by arith_step)
      rw [resume,k_saved]
      stop_step

theorem evacuate_ok (t : Tree τ) (g h : Heap τ) (n : Nat) (p : Ptr τ) :
    let z := Phys.evacuating t g h n p
    Fires (.evacuate t g h n p) (erase z) (192*z.code.time) (80*z.code.high) := by
  induction n generalizing p with
  | zero =>
    rw [Phys.evacuating]
    enter_step
    rw [dispatch,op_evacuate]
    stop_step
  | succ n ih =>
    rw [Phys.evacuating]
    cases e : Phys.peekF g p with
    | none =>
      enter_step
      simp only [dispatch,op_evacuate,e]
      stop_step
    | some b =>
      enter_step
      simp only [dispatch,op_evacuate,e]
      refine invoke (ih _) ?_ (by arith_step) (by arith_step)
      simp only [resume,k_evacuated,erase]
      refine invoke (sweep_ok ..) ?_ (by arith_step) (by arith_step)
      rw [resume,k_saved]
      stop_step

end Engine
end Interval.Live
