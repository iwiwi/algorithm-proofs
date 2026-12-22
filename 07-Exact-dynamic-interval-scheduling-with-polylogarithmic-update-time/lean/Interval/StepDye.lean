module

public import Interval.StepMerge

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

theorem dyeL_ok (h : Heap τ) (p : Two τ) (v : Value τ) :
    let z := Phys.dyeL h p v
    Fires (.dye h false p v) (meter z) (16*z.code.time) (16*z.code.high) := by
  simp only [Phys.dyeL]
  cases e : (Phys.edgePoint h true h.length p.full).value with
  | none =>
    enter_step
    simp only [dispatch,op_dye,Bool.not_false]
    refine invoke (border_ok ..) ?_ (by arith_step) (by arith_step)
    simp only [resume,k_fill,e]
    stop_step
  | some y =>
    enter_step
    simp only [dispatch,op_dye,Bool.not_false]
    refine invoke (border_ok ..) ?_ (by arith_step) (by arith_step)
    simp only [resume,k_fill,e]
    refine invoke (cutL_ok ..) ?_ (by arith_step) (by arith_step)
    simp only [resume,k_dyed,Bool.false_eq_true,ite_false,meter]
    refine invoke (merge_ok ..) ?_ (by arith_step) (by arith_step)
    rw [resume,k_increase]
    stop_step

theorem dyeR_ok (h : Heap τ) (p : Two τ) (v : Value τ) :
    let z := Phys.dyeR h p v
    Fires (.dye h true p v) (meter z) (16*z.code.time) (16*z.code.high) := by
  simp only [Phys.dyeR]
  cases e : (Phys.edgePoint h false h.length p.full).value with
  | none =>
    enter_step
    simp only [dispatch,op_dye,Bool.not_true]
    refine invoke (border_ok ..) ?_ (by arith_step) (by arith_step)
    simp only [resume,k_fill,e]
    stop_step
  | some y =>
    enter_step
    simp only [dispatch,op_dye,Bool.not_true]
    refine invoke (border_ok ..) ?_ (by arith_step) (by arith_step)
    simp only [resume,k_fill,e]
    refine invoke (cutR_ok ..) ?_ (by arith_step) (by arith_step)
    simp only [resume,k_dyed,ite_true,meter]
    refine invoke (merge_ok ..) ?_ (by arith_step) (by arith_step)
    rw [resume,k_increase]
    stop_step

theorem spread_ok (h : Heap τ) (k : Point τ) (p q : Two τ) (v : Value τ) :
    let z := Phys.spreading h k p q v
    Fires (.spread h k p q v) (meter z) (16*z.code.time) (16*z.code.high) := by
  simp only [Phys.spreading]
  enter_step
  rw [dispatch,op_spread]
  refine invoke (dyeL_ok ..) ?_ (by arith_step) (by arith_step)
  simp only [resume,k_coat,meter]
  refine invoke (dyeR_ok ..) ?_ (by arith_step) (by arith_step)
  simp only [resume,k_coated,meter]
  refine invoke (merge_ok ..) ?_ (by arith_step) (by arith_step)
  rw [resume,k_increase]
  stop_step

end Engine
end Interval.Live
