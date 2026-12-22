module

public import Interval.StepEmit

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

theorem plan_ok (d n : Nat) (xs : Commands τ) :
    let m := planning d n xs
    m.value.rest.length ≤ xs.length ∧ planCells m.value.plan = m.value.ticks ∧
    m.value.ticks = m.code.time ∧ m.value.ticks ≤ m.code.high ∧
    Fires (.plan d n xs) m.value (8*m.code.time) (4*m.code.high+xs.length) := by
  induction d generalizing n xs with
  | zero =>
    rw [planning]
    refine ⟨Nat.le_refl _,rfl,rfl,Nat.le_refl _,?_⟩
    enter_step
    rw [dispatch,op_plan]
    refine finishStep rfl (by arith_step) ?_
    simp only [resultCells,planCells,Proc.pure,leaf_high]
    omega
  | succ d ih =>
    rw [planning]
    split
    next small =>
      have shorter : xs.tail.length ≤ xs.length := by simp
      refine ⟨shorter,rfl,rfl,Nat.le_refl _,?_⟩
      enter_step
      simp only [dispatch,op_plan,small,ite_true]
      refine finishStep rfl (by arith_step) ?_
      simp only [resultCells,planCells,Proc.pure,leaf_high]
      omega
    next big =>
      obtain ⟨ll,lp,lt,lh,li⟩ := ih (n/2) xs
      obtain ⟨rl,rp,rt,rh,ri⟩ := ih (n-n/2) (planning d (n/2) xs).value.rest
      refine ⟨Nat.le_trans rl ll,by simp only [planCells,lp,rp],by arith_step,by arith_step,?_⟩
      enter_step
      simp only [dispatch,op_plan,ite_eq_right big]
      refine invoke li ?_ (by arith_step) (by arith_step)
      rw [resume,k_planL]
      refine invoke ri ?_ (by arith_step) (by arith_step)
      rw [resume,k_planR]
      refine finishStep rfl (by arith_step) ?_
      simp only [resultCells,planCells]
      arith_step

end Engine
end Interval.Live
