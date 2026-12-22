module

public import Interval.StepEdges

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

theorem meld_ok (h : Heap τ) (k : Point τ) (n : Nat) (p q : Ptr τ) :
    let y := Phys.melding h k n p q
    Fires (.meld h k n p q) (meter y) (8*y.code.time) (8*y.code.high) := by
  induction n generalizing p q with
  | zero =>
    rw [Phys.melding]
    enter_step
    rw [dispatch,op_meld]
    stop_step
  | succ n ih =>
    simp only [Phys.melding]
    split
    next c =>
      cases e : Phys.peek h p with
      | run =>
        enter_step
        simp only [dispatch,op_meld,c,ite_true,e]
        stop_step
      | node _ _ _ x l r =>
        enter_step
        simp only [dispatch,op_meld,c,ite_true,e]
        refine invoke (ih r q) ?_ (by arith_step) (by arith_step)
        rw [resume,k_balanceL]
        stop_step
    next c =>
      split
      next d =>
        cases e : Phys.peek h q with
        | run =>
          enter_step
          simp only [dispatch,op_meld,ite_eq_right c,d,ite_true,e]
          stop_step
        | node _ _ _ x l r =>
          enter_step
          simp only [dispatch,op_meld,ite_eq_right c,d,ite_true,e]
          refine invoke (ih p l) ?_ (by arith_step) (by arith_step)
          rw [resume,k_balanceR]
          stop_step
      next d =>
        enter_step
        simp only [dispatch,op_meld,ite_eq_right c,ite_eq_right d]
        stop_step

theorem join_ok (h : Heap τ) (k : Point τ) (p q : Ptr τ) :
    let y := Phys.joining h k p q
    Fires (join h k p q) (meter y) (8*y.code.time) (8*y.code.high) := meld_ok ..

end Engine
end Interval.Live
