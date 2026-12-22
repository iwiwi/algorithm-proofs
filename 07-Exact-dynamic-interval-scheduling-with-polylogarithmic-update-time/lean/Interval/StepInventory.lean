module

public import Interval.StepCompile

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

theorem append_ok (xs ys : Jobs τ) :
    Fires (.append xs ys) (xs++ys) (4*xs.length+2) (1+xs.length+ys.length) := by
  induction xs with
  | nil =>
    enter_step
    rw [dispatch,op_append,List.nil_append]
    stop_step
  | cons i xs ih =>
    enter_step
    rw [dispatch,op_append]
    refine invoke ih ?_ (by arith_step) (by arith_step)
    rw [resume,k_cons,List.cons_append]
    refine finishStep rfl (by arith_step) ?_
    simp only [resultCells,List.length_cons,List.length_append]
    omega

theorem enumerate_ok (h : Heap τ) (n : Nat) (p : Ptr τ) :
    let z := Phys.enumerate h n p
    z.value.length ≤ z.code.high ∧
    Fires (.enumerate h n p) z.value (8*z.code.time) (4*z.code.high) := by
  induction n generalizing p with
  | zero =>
    rw [Phys.enumerate]
    refine ⟨by arith_step,?_⟩
    enter_step
    rw [dispatch,op_enumerate]
    stop_step
  | succ n ih =>
    rw [Phys.enumerate]
    cases e : Phys.cargo h p with
    | empty | one =>
      refine ⟨by arith_step,?_⟩
      enter_step
      simp only [dispatch,op_enumerate,e]
      stop_step
    | node m l r =>
      dsimp only
      split
      next empty =>
        refine ⟨by arith_step,?_⟩
        enter_step
        simp only [dispatch,op_enumerate,e,empty,ite_true]
        stop_step
      next nonempty =>
        obtain ⟨_,il⟩ := ih l
        obtain ⟨_,ir⟩ := ih r
        refine ⟨?_,?_⟩
        · simp only [List.length_append]
          arith_step
        enter_step
        simp only [dispatch,op_enumerate,e,ite_eq_right nonempty]
        refine invoke il ?_ (by arith_step) (by arith_step)
        rw [resume,k_listedL]
        refine invoke ir ?_ (by arith_step) (by arith_step)
        rw [resume,k_listedR]
        exact jump (append_ok ..) (by arith_step) (by arith_step)

theorem partition_ok (x : Token τ) (xs : Jobs τ) :
    let p := Eval.partition x xs
    p.value.1.length+p.value.2.length = xs.length ∧
    Fires (.partition x xs) p.value (4*p.code.time) (1+xs.length) := by
  induction xs with
  | nil =>
    rw [Eval.partition]
    refine ⟨rfl,?_⟩
    enter_step
    rw [dispatch,op_partition]
    stop_step
  | cons i xs ih =>
    obtain ⟨len,r⟩ := ih
    rw [Eval.partition]
    refine ⟨?_,?_⟩
    · dsimp only
      split <;> arith_step
    enter_step
    rw [dispatch,op_partition]
    refine invoke r ?_ (by arith_step) (by arith_step)
    rw [resume,k_partition]
    split <;> stop_step

end Engine
end Interval.Live
