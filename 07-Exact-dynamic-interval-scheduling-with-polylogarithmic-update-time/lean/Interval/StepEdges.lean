module

public import Interval.StepRules

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

theorem first_ok (h : Heap τ) (n : Nat) (p : Ptr τ) (a : Nat) :
    let y := Phys.firstTag h n p
    Fires (.first h n p a) (y.value,a+y.code.time) (4*y.code.time) 1 := by
  induction n generalizing p a with
  | zero =>
    rw [Phys.firstTag]
    enter_step
    rw [dispatch,op_first]
    stop_step
  | succ n ih =>
    rw [Phys.firstTag]
    cases e : Phys.peek h p with
    | run v =>
      enter_step
      rw [dispatch,op_first,e]
      stop_step
    | node m x y k l r =>
      enter_step
      simp only [dispatch,op_first,e]
      refine jumpEq (ih l (a+1)) ?_ (by arith_step) (by omega)
      simp only [descend,Trace.time,Nat.add_assoc]

theorem border_ok (h : Heap τ) (right : Bool) (n : Nat) (p : Ptr τ) :
    let y := Phys.edgePoint h right n p
    Fires (.border h right n p) (y.value,y.code.time) (4*y.code.time) (4*y.code.high) := by
  induction n generalizing p with
  | zero =>
    rw [Phys.edgePoint]
    enter_step
    rw [dispatch,op_border]
    stop_step
  | succ n ih =>
    rw [Phys.edgePoint]
    cases e : Phys.peek h p with
    | run v =>
      enter_step
      rw [dispatch,op_border,e]
      stop_step
    | node m x y k l r =>
      cases right <;> simp only [Bool.false_eq_true,ite_false,ite_true] at *
      all_goals
        enter_step
        simp only [dispatch,op_border,e,Bool.false_eq_true,ite_false,ite_true]
        refine invoke (ih _) ?_ (by arith_step) (by arith_step)
        rw [resume,k_boundary]
        stop_step

end Engine
end Interval.Live
