module

public import Interval.StepLists

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

theorem weave_ok (xs ys : Jobs τ) :
    let z := Eval.weave before xs ys
    z.value.length = xs.length + ys.length ∧
    Fires (.weave xs ys) z.value (4*z.code.time) (1+xs.length+ys.length) := by
  induction xs generalizing ys with
  | nil =>
    simp only [Eval.weave,Eval.duplicate]
    refine ⟨by simp,?_⟩
    enter_step
    rw [dispatch,op_weave]
    stop_step
  | cons x xs ix =>
    induction ys with
    | nil =>
      simp only [Eval.weave,Eval.duplicate]
      refine ⟨by simp,?_⟩
      enter_step
      rw [dispatch,op_weave.eq_def]
      stop_step
    | cons y ys iy =>
      rw [Eval.weave]
      split
      next left =>
        obtain ⟨len,go⟩ := ix (y::ys)
        rw [List.length_cons] at len
        refine ⟨by arith_step,?_⟩
        enter_step
        simp only [dispatch,op_weave,left,ite_true]
        refine invoke go ?_ (by arith_step) (by arith_step)
        rw [resume,k_cons]
        stop_step
      next right =>
        obtain ⟨len,go⟩ := iy
        rw [List.length_cons] at len
        refine ⟨by arith_step,?_⟩
        enter_step
        simp only [dispatch,op_weave,ite_eq_right right]
        refine invoke go ?_ (by arith_step) (by arith_step)
        rw [resume,k_cons]
        stop_step

theorem sort_ok (d : Nat) (xs : Jobs τ) :
    let z := Eval.sorting before d xs
    z.value.length = xs.length ∧
    Fires (.sort d xs) z.value (8*z.code.time) (4*z.code.high) := by
  induction d generalizing xs with
  | zero =>
    rw [Eval.sorting]
    refine ⟨rfl,?_⟩
    enter_step
    rw [dispatch,op_sort]
    stop_step
  | succ d ih =>
    match xs with
    | [] | [_] =>
      rw [Eval.sorting]
      refine ⟨rfl,?_⟩
      enter_step
      rw [dispatch,op_sort]
      stop_step
    | x::y::ys =>
      let xs := x::y::ys
      let z := Eval.bisect ((xs.length+1)/2) xs
      obtain ⟨len,cut⟩ := bisect_ok ((xs.length+1)/2) xs
      obtain ⟨ll,li⟩ := ih z.value.1
      obtain ⟨rl,ri⟩ := ih z.value.2
      obtain ⟨wl,wi⟩ := weave_ok (Eval.sorting before d z.value.1).value
        (Eval.sorting before d z.value.2).value
      rw [Eval.sorting]
      refine ⟨wl.trans (by rw [ll,rl]; exact len),?_⟩
      simp only [z,xs,List.length_cons,Nat.add_assoc] at len cut ll li rl ri wl wi
      enter_step
      simp only [dispatch,op_sort,List.length_cons]
      refine invoke cut ?_ (by arith_step) (by arith_step)
      rw [resume,k_cut]
      refine invoke li ?_ (by arith_step) (by arith_step)
      rw [resume,k_sortL]
      refine invoke ri ?_ (by arith_step) (by arith_step)
      rw [resume,k_sortR]
      exact jump wi (by arith_step) (by arith_step)

end Engine
end Interval.Live
