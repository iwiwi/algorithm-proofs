module

public import Interval.StepPop

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

theorem push_ok (w : Params) (t : Tree τ) (h : Heap τ) (r : Nat) (xs : Jobs τ) (p : Ptr τ) :
    let z := Phys.pushing w t h r xs p
    Fires (.push w t h r xs p) (erase z)
      (160*z.code.time) (max (2+xs.length) (80*z.code.high)) := by
  simp only [Phys.pushing]
  enter_step
  rw [dispatch,op_push]
  refine invoke (construct_ok ..) ?_ (by arith_step) (by arith_step)
  rw [resume,k_saved]
  stop_step

theorem carry_ok (w : Params) (t : Tree τ) (h : Heap τ) (r : Nat) (xs : Jobs τ)
    (n : Nat) (p : Ptr τ) :
    let z := Phys.carrying w t h r xs n p
    Fires (.carry w t h r xs n p) (erase z)
      (192*z.code.time) (max (2+xs.length) (80*z.code.high)) := by
  induction n generalizing xs r p with
  | zero =>
    rw [Phys.carrying]
    have pos := (Fires.starts (push_ok w t h r xs p)).1
    enter_step
    rw [dispatch,op_carry]
    exact jump (push_ok ..) (by arith_step) (by arith_step)
  | succ n ih =>
    rw [Phys.carrying]
    cases e : Phys.peekF h p with
    | none =>
      have pos := (Fires.starts (push_ok w t h r xs p)).1
      enter_step
      simp only [dispatch,op_carry,e]
      exact jump (push_ok ..) (by arith_step) (by arith_step)
    | some b =>
      dsimp only
      split
      next same =>
        enter_step
        simp only [dispatch,op_carry,e,same,ite_true]
        refine invoke (enumerate_ok ..).2 ?_ (by arith_step) (by arith_step)
        rw [resume,k_carryJobs]
        refine invoke (append_ok ..) ?_ (by arith_step) (by arith_step)
        rw [resume,k_carryNext]
        exact jump (ih _ _ _) (by arith_step) (by rw [List.length_append]; arith_step)
      next diff =>
        have pos := (Fires.starts (push_ok w t h r xs p)).1
        enter_step
        simp only [dispatch,op_carry,e,ite_eq_right diff]
        exact jump (push_ok ..) (by arith_step) (by arith_step)

end Engine
end Interval.Live
