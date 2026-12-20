module

public import Interval.StepSort

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

theorem select_ok (d : Nat) (xs : Toks τ) :
    let z := Eval.selectTree d xs
    Fires (.select d xs) z.value (8*z.code.time) (4*z.code.high) := by
  induction d generalizing xs with
  | zero =>
    rw [Eval.selectTree]
    enter_step
    rw [dispatch,op_select]
    stop_step
  | succ d ih =>
    cases xs with
    | nil =>
      rw [Eval.selectTree]
      enter_step
      rw [dispatch,op_select]
      stop_step
    | cons i xs =>
      obtain ⟨_,sp⟩ := split_ok ((i::xs).length/2) (i::xs)
      rw [Eval.selectTree]
      cases e : (Eval.bisect ((i::xs).length/2) (i::xs)).value.2 <;>
        enter_step <;> rw [dispatch,op_select] <;>
        refine invoke sp ?_ (by arith_step) (by arith_step) <;>
        simp only [resume,k_select,e]
      · stop_step
      · refine invoke (ih _) ?_ (by arith_step) (by arith_step)
        rw [resume,k_selectL]
        refine invoke (ih _) ?_ (by arith_step) (by arith_step)
        rw [resume,k_selectR]
        stop_step


theorem setup_ok (w : Params) (xs : Jobs τ) :
    let z := Eval.setup w xs
    xs.length ≤ z.code.high ∧
    Fires (.setup w xs) z.value (16*z.code.time) (8*z.code.high) := by
  have eq : Eval.ordered xs = Eval.sorting before xs.length xs := rfl
  obtain ⟨len,go⟩ := sort_ok xs.length xs
  simp only [Eval.setup,eq]
  refine ⟨by arith_step,?_⟩
  enter_step
  rw [dispatch,op_setup]
  refine invoke go ?_ (by arith_step) (by arith_step)
  rw [resume,k_sorted]
  refine invoke (map_ok ..) ?_ (by arith_step) (by arith_step)
  rw [resume,k_keys]
  refine invoke (select_ok ..) ?_ (by arith_step) (by arith_step)
  rw [resume,k_spatial]
  refine invoke (tabulate_ok ..).2 ?_ (by arith_step) (by arith_step)
  rw [resume,k_dictionary]
  stop_step

end Engine
end Interval.Live
