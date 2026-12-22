module

public import Interval.StepCarry

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

theorem lookup_ok (s : Slots τ) (d k : Nat) :
    let z := Eval.lookup s d k
    Fires (.lookup s d k) z.value (4*z.code.time) (2*z.code.high) := by
  induction d generalizing s k with
  | zero =>
    rw [Eval.lookup]
    enter_step
    rw [dispatch,op_lookup]
    stop_step
  | succ d ih =>
    rw [Eval.lookup]
    enter_step
    rw [dispatch,op_lookup]
    split <;> exact jump (ih _ _) (by arith_step) (by arith_step)

theorem assign_ok (s : Slots τ) (v : Option (J τ)) (d k : Nat) :
    let z := Eval.assign s v d k
    Fires (.assign s v d k) z.value (4*z.code.time) (2*z.code.high) := by
  induction d generalizing s k with
  | zero =>
    rw [Eval.assign]
    enter_step
    rw [dispatch,op_assign]
    stop_step
  | succ d ih =>
    rw [Eval.assign]
    split
    next left =>
      enter_step
      simp only [dispatch,op_assign,left,ite_true]
      refine invoke (ih _ _) ?_ (by arith_step) (by arith_step)
      rw [resume,k_assignL]
      stop_step
    next right =>
      enter_step
      simp only [dispatch,op_assign,ite_eq_right right]
      refine invoke (ih _ _) ?_ (by arith_step) (by arith_step)
      rw [resume,k_assignR]
      stop_step

theorem tabulate_ok (w : Params) (xs : Jobs τ) :
    let z := Eval.tabulate w xs
    xs.length ≤ z.code.high ∧
    Fires (.tabulate w xs) z.value (4*z.code.time) (2*z.code.high) := by
  induction xs with
  | nil =>
    rw [Eval.tabulate]
    refine ⟨by arith_step,?_⟩
    enter_step
    rw [dispatch,op_tabulate]
    stop_step
  | cons i xs ih =>
    obtain ⟨len,go⟩ := ih
    rw [Eval.tabulate]
    refine ⟨by arith_step,?_⟩
    enter_step
    rw [dispatch,op_tabulate]
    refine invoke go ?_ (by arith_step) (by arith_step)
    rw [resume,k_tabulate]
    exact jump (assign_ok ..) (by arith_step) (by arith_step)

end Engine
end Interval.Live
