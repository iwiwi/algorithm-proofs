module

public import Interval.StepCuts

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

theorem merge_ok (h : Heap τ) (k : Point τ) (p q : Ptr τ) :
    let z := Phys.merging h k p q
    Fires (.merge h k p q) (meter z) (16*z.code.time) (16*z.code.high) := by
  simp only [Phys.merging]
  split
  next same =>
    cases e : (Phys.edgePoint h false h.length q).value with
    | none =>
      enter_step
      rw [dispatch,op_merge]
      refine invoke (first_ok ..) ?_ (by arith_step) (by arith_step)
      simp only [resume,k_seam,same,ite_true]
      refine invoke (border_ok ..) ?_ (by arith_step) (by arith_step)
      simp only [resume,k_cross,e]
      stop_step
    | some y =>
      enter_step
      rw [dispatch,op_merge]
      refine invoke (first_ok ..) ?_ (by arith_step) (by arith_step)
      simp only [resume,k_seam,same,ite_true]
      refine invoke (border_ok ..) ?_ (by arith_step) (by arith_step)
      simp only [resume,k_cross,e]
      refine invoke (cutR_ok ..) ?_ (by arith_step) (by arith_step)
      simp only [resume,k_trimmed,meter]
      refine invoke (join_ok ..) ?_ (by arith_step) (by arith_step)
      rw [resume,k_increase]
      stop_step
  next same =>
    enter_step
    rw [dispatch,op_merge]
    refine invoke (first_ok ..) ?_ (by arith_step) (by arith_step)
    simp only [resume,k_seam,ite_eq_right same]
    refine invoke (join_ok ..) ?_ (by arith_step) (by arith_step)
    rw [resume,k_increase]
    stop_step

end Engine
end Interval.Live
