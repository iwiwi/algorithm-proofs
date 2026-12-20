module

public import Interval.StepCombine

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

theorem sliceL_ok (h : Heap τ) (k : Point τ) (s : Sources τ) :
    let z := Phys.slicing Phys.cutL h k s
    Fires (.slice h false k s) (meter z) (16*z.code.time) (16*z.code.high) := by
  simp only [Phys.slicing]
  enter_step
  rw [dispatch,op_slice]
  refine invoke (cutL_ok ..) ?_ (by arith_step) (by arith_step)
  simp only [resume,k_sliceFull,meter]
  refine invoke (cutL_ok ..) ?_ (by arith_step) (by arith_step)
  simp only [resume,k_sliceMask,meter]
  refine invoke (cutL_ok ..) ?_ (by arith_step) (by arith_step)
  rw [resume,k_sliceBase]
  stop_step

theorem sliceR_ok (h : Heap τ) (k : Point τ) (s : Sources τ) :
    let z := Phys.slicing Phys.cutR h k s
    Fires (.slice h true k s) (meter z) (16*z.code.time) (16*z.code.high) := by
  simp only [Phys.slicing]
  enter_step
  rw [dispatch,op_slice]
  refine invoke (cutR_ok ..) ?_ (by arith_step) (by arith_step)
  simp only [resume,k_sliceFull,meter]
  refine invoke (cutR_ok ..) ?_ (by arith_step) (by arith_step)
  simp only [resume,k_sliceMask,meter]
  refine invoke (cutR_ok ..) ?_ (by arith_step) (by arith_step)
  rw [resume,k_sliceBase]
  stop_step


end Engine
end Interval.Live
