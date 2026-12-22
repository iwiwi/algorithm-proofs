module

public import Interval.StepBuild

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

theorem rejoin_ok (w : Params) (z : Fence τ) (x : Token τ) (h : Heap τ)
    (old : Rgn τ) (s : Base τ) (l r : Rgn τ) (y : Point τ) (size : Nat) :
    let u := Phys.rejoin w z x h old s l r y size
    Fires (.rejoin w z x h old s l r y size) (erase u)
      (128*u.code.time+16) (64*u.code.high+4) := by
  simp only [Phys.rejoin]
  enter_step
  rw [dispatch,op_rejoin]
  refine invoke (tall_ok ..) ?_ (by arith_step) (by arith_step)
  rw [resume,k_newHeight]
  refine invoke (change_ok ..) ?_ (by arith_step) (by arith_step)
  rw [resume,k_repaired]
  stop_step

theorem revise_ok (w : Params) (z : Fence τ) (i : J τ) (t : Tree τ) (h : Heap τ)
    (u : Rgn τ) (s : Base τ) :
    let v := Phys.revising w z i t h u s
    Fires (.revise w z i t h u s) (erase v) (160*v.code.time) (80*v.code.high) := by
  induction t generalizing z h u s with
  | empty =>
    rw [Phys.revising]
    enter_step
    rw [dispatch,op_revise]
    stop_step
  | node m x l r il ir =>
    rw [Phys.revising]
    split
    next left =>
      enter_step
      simp only [dispatch,op_revise,left,ite_true]
      refine invoke (il _ _ _ _) ?_ (by arith_step) (by arith_step)
      simp only [resume,k_editL,erase]
      refine invoke (view_ok ..) ?_ (by arith_step) (by arith_step)
      rw [resume,k_editPoint]
      exact jump (rejoin_ok ..) (by arith_step) (by arith_step)
    next right =>
      enter_step
      simp only [dispatch,op_revise,ite_eq_right right]
      refine invoke (ir _ _ _ _) ?_ (by arith_step) (by arith_step)
      simp only [resume,k_editR,erase]
      exact jump (rejoin_ok ..) (by arith_step) (by arith_step)

end Engine
end Interval.Live
