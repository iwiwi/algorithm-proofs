module

public import Interval.StepFramesRun

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

theorem pop_ok (w : Params) (t : Tree τ) (i : J τ) (h : Heap τ) (n : Nat) (p : Ptr τ) :
    let z := Phys.popping w t i h n p
    Fires (.pop w t i h n p) (erase z) (192*z.code.time) (80*z.code.high) := by
  induction n generalizing p with
  | zero =>
    rw [Phys.popping]
    enter_step
    rw [dispatch,op_pop]
    stop_step
  | succ n ih =>
    rw [Phys.popping]
    cases e : Phys.peekF h p with
    | none =>
      enter_step
      simp only [dispatch,op_pop,e]
      stop_step
    | some b =>
      enter_step
      simp only [dispatch,op_pop,e]
      refine invoke (owns_ok ..) ?_ (by arith_step) (by arith_step)
      rw [resume,k_found]
      split
      · refine invoke (revise_ok ..) ?_ (by arith_step) (by arith_step)
        rw [resume,k_updated]
        stop_step
      · refine invoke (ih _) ?_ (by arith_step) (by arith_step)
        simp only [resume,k_popped,erase]
        refine invoke (revise_ok ..) ?_ (by arith_step) (by arith_step)
        rw [resume,k_updated]
        stop_step

end Engine
end Interval.Live
