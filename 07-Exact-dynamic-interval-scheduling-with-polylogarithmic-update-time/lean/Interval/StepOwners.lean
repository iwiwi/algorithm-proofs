module

public import Interval.StepMove

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

theorem owns_ok (h : Heap τ) (i : J τ) (t : Tree τ) (p : Ptr τ) :
    let z := Phys.ownerSearch h i t p
    Fires (.owns h i t p) z.value (4*z.code.time) 1 := by
  induction t generalizing p with
  | empty =>
    rw [Phys.ownerSearch]
    enter_step
    rw [dispatch,op_owns]
    stop_step
  | node _ x l r il ir =>
    rw [Phys.ownerSearch]
    split
    next a =>
      enter_step
      simp only [dispatch,op_owns,a,ite_true]
      exact jump (il _) (by arith_step) (Nat.le_refl _)
    next a =>
      enter_step
      simp only [dispatch,op_owns,ite_eq_right a]
      exact jump (ir _) (by arith_step) (Nat.le_refl _)

theorem collect_ok (h : Heap τ) (n : Nat) (p : Ptr τ) :
    let z := Phys.collect h n p
    z.value.length ≤ z.code.high ∧
    Fires (.collect h n p) z.value (8*z.code.time) (4*z.code.high) := by
  induction n generalizing p with
  | zero =>
    rw [Phys.collect]
    refine ⟨by arith_step,?_⟩
    enter_step
    rw [dispatch,op_collect]
    stop_step
  | succ n ih =>
    rw [Phys.collect]
    cases e : Phys.peekF h p with
    | none =>
      refine ⟨by arith_step,?_⟩
      enter_step
      simp only [dispatch,op_collect,e]
      stop_step
    | some b =>
      refine ⟨?_,?_⟩
      · simp only [List.length_append]
        arith_step
      enter_step
      simp only [dispatch,op_collect,e]
      refine invoke (enumerate_ok ..).2 ?_ (by arith_step) (by arith_step)
      rw [resume,k_collected]
      refine invoke (ih _).2 ?_ (by arith_step) (by arith_step)
      rw [resume,k_listedR]
      exact jump (append_ok ..) (by arith_step) (by arith_step)

end Engine
end Interval.Live
