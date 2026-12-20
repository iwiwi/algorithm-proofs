module

public import Interval.StepMeld

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

theorem cutL_ok (h : Heap τ) (y : Point τ) (n : Nat) (p : Ptr τ) :
    let z := Phys.cutL h y n p
    Fires (.clip h false y n p) (meter z) (8*z.code.time) (8*z.code.high) := by
  induction n generalizing p with
  | zero =>
    rw [Phys.cutL]
    enter_step
    rw [dispatch,op_clip]
    stop_step
  | succ n ih =>
    rw [Phys.cutL]
    cases e : Phys.peek h p with
    | run =>
      enter_step
      simp only [dispatch,op_clip,e]
      stop_step
    | node _ _ _ k l r =>
      dsimp only
      split
      next a =>
        enter_step
        simp only [dispatch,op_clip,e,Bool.false_eq_true,if_false,a,if_true]
        refine invoke (ih l) ?_ (by arith_step) (by arith_step)
        rw [resume,k_increase]
        stop_step
      next a =>
        split
        next b =>
          enter_step
          simp only [dispatch,op_clip,e,Bool.false_eq_true,if_false,if_neg a,b,if_true]
          refine invoke (ih r) ?_ (by arith_step) (by arith_step)
          simp only [resume,k_clipJoin,Bool.false_eq_true,if_false,meter]
          refine invoke (join_ok _ _ _ _) ?_ (by arith_step) (by arith_step)
          rw [resume,k_increase]
          stop_step
        next b =>
          enter_step
          simp only [dispatch,op_clip,e,Bool.false_eq_true,if_false,if_neg a,if_neg b]
          stop_step

theorem cutR_ok (h : Heap τ) (y : Point τ) (n : Nat) (p : Ptr τ) :
    let z := Phys.cutR h y n p
    Fires (.clip h true y n p) (meter z) (8*z.code.time) (8*z.code.high) := by
  induction n generalizing p with
  | zero =>
    rw [Phys.cutR]
    enter_step
    rw [dispatch,op_clip]
    stop_step
  | succ n ih =>
    rw [Phys.cutR]
    cases e : Phys.peek h p with
    | run =>
      enter_step
      simp only [dispatch,op_clip,e]
      stop_step
    | node _ _ _ k l r =>
      dsimp only
      split
      next a =>
        enter_step
        simp only [dispatch,op_clip,e,a,if_true]
        refine invoke (ih r) ?_ (by arith_step) (by arith_step)
        rw [resume,k_increase]
        stop_step
      next a =>
        split
        next b =>
          enter_step
          simp only [dispatch,op_clip,e,if_neg a,b,if_true]
          refine invoke (ih l) ?_ (by arith_step) (by arith_step)
          simp only [resume,k_clipJoin,if_true,meter]
          refine invoke (join_ok _ _ _ _) ?_ (by arith_step) (by arith_step)
          rw [resume,k_increase]
          stop_step
        next b =>
          enter_step
          simp only [dispatch,op_clip,e,if_true,if_neg a,if_neg b]
          stop_step


end Engine
end Interval.Live
