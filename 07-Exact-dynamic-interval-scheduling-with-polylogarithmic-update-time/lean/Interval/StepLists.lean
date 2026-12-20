module

public import Interval.StepSlots

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

theorem bisect_ok (d : Nat) (xs : Jobs τ) :
    let z := Eval.bisect d xs
    z.value.1.length + z.value.2.length = xs.length ∧
    Fires (.bisect d xs) z.value (4*z.code.time) (1+xs.length) := by
  induction d generalizing xs with
  | zero =>
    simp only [Eval.bisect,Eval.duplicate]
    refine ⟨by simp,?_⟩
    enter_step
    rw [dispatch,op_bisect]
    stop_step
  | succ d ih =>
    cases xs with
    | nil =>
      rw [Eval.bisect]
      refine ⟨rfl,?_⟩
      enter_step
      rw [dispatch,op_bisect]
      stop_step
    | cons i xs =>
      obtain ⟨len,go⟩ := ih xs
      rw [Eval.bisect]
      refine ⟨by arith_step,?_⟩
      enter_step
      rw [dispatch,op_bisect]
      refine invoke go ?_ (by arith_step) (by arith_step)
      rw [resume,k_bisect]
      stop_step

theorem split_ok (d : Nat) (xs : Toks τ) :
    let z := Eval.bisect d xs
    z.value.1.length + z.value.2.length = xs.length ∧
    Fires (.split d xs) z.value (4*z.code.time) (1+xs.length) := by
  induction d generalizing xs with
  | zero =>
    simp only [Eval.bisect,Eval.duplicate]
    refine ⟨by simp,?_⟩
    enter_step
    rw [dispatch,op_split]
    stop_step
  | succ d ih =>
    cases xs with
    | nil =>
      rw [Eval.bisect]
      refine ⟨rfl,?_⟩
      enter_step
      rw [dispatch,op_split]
      stop_step
    | cons i xs =>
      obtain ⟨len,go⟩ := ih xs
      rw [Eval.bisect]
      refine ⟨by arith_step,?_⟩
      enter_step
      rw [dispatch,op_split]
      refine invoke go ?_ (by arith_step) (by arith_step)
      rw [resume,k_split]
      stop_step

theorem map_ok (xs : Jobs τ) :
    Fires (.map xs) (xs.map finish) (4*xs.length+2) (1+xs.length) := by
  induction xs with
  | nil =>
    enter_step
    rw [dispatch,op_map,List.map_nil]
    stop_step
  | cons i xs ih =>
    enter_step
    rw [dispatch,op_map]
    refine invoke ih ?_ (by arith_step) (by arith_step)
    rw [resume,k_map,List.map_cons]
    refine finishStep rfl (by arith_step) ?_
    simp only [resultCells,List.length_cons,List.length_map]
    omega

theorem concat_ok (xs ys : Toks τ) :
    Fires (.concat xs ys) (xs++ys) (4*xs.length+2) (1+xs.length+ys.length) := by
  induction xs with
  | nil =>
    enter_step
    rw [dispatch,op_concat,List.nil_append]
    stop_step
  | cons x xs ih =>
    enter_step
    rw [dispatch,op_concat]
    refine invoke ih ?_ (by arith_step) (by arith_step)
    rw [resume,k_map,List.cons_append]
    refine finishStep rfl (by arith_step) ?_
    simp only [resultCells,List.length_cons,List.length_append]
    omega

end Engine
end Interval.Live
