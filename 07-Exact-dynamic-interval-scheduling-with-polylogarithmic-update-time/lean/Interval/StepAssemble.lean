module

public import Interval.StepClip

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

theorem assemble_ok (h : Heap τ) (m : Plan τ) (s : Sources τ) :
    let z := Phys.assembling h m s
    Fires (.assemble h m s) (meter z) (32*z.code.time) (32*z.code.high + planCells m) := by
  induction m generalizing h s with
  | page action =>
    rw [Phys.assembling]
    enter_step
    rw [dispatch,op_assemble]
    stop_step
  | node k l r il ir =>
    rw [Phys.assembling]
    enter_step
    rw [dispatch,op_assemble,planCells]
    refine invoke (sliceL_ok ..) ?_ (by arith_step) (by arith_step)
    simp only [resume,k_halfL,meter]
    refine invoke (sliceR_ok ..) ?_ (by arith_step) (by arith_step)
    simp only [resume,k_halfR,meter]
    refine invoke (il _ _) ?_ (by arith_step) (by arith_step)
    simp only [resume,k_assembledL,meter]
    refine invoke (ir _ _) ?_ (by arith_step) (by arith_step)
    simp only [resume,k_assembledR,meter]
    refine invoke (fuse_ok ..) ?_ (by arith_step) (by arith_step)
    rw [resume,k_united]
    stop_step

end Engine
end Interval.Live
