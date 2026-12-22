module

public import Interval.StepReplace

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

theorem insert_ok (x : Token τ) {t : Tree τ} (bal : t.balanced) :
    let z := Eval.inserting x t
    z.value.2.length ≤ z.code.high ∧
    Fires (.insert x t) (z.value.1.tree,z.value.2) (8*z.code.time) (4*z.code.high) := by
  induction t with
  | empty =>
    rw [Eval.inserting]
    refine ⟨by arith_step,?_⟩
    enter_step
    rw [dispatch,op_insert]
    stop_step
  | node n y l r il ir =>
    have rep := replace_ok bal x
    obtain ⟨_,_,_,bl,br⟩ := bal
    obtain ⟨ll,li⟩ := il bl
    obtain ⟨rl,ri⟩ := ir br
    rw [Eval.inserting]
    split
    next left =>
      split
      next bad =>
        refine ⟨by arith_step,?_⟩
        enter_step
        simp only [dispatch,op_insert,left,bad,ite_true]
        refine invoke rep ?_ (by arith_step) (by arith_step)
        rw [resume,k_inserted]
        stop_step
      next good =>
        refine ⟨by arith_step,?_⟩
        enter_step
        simp only [dispatch,op_insert,left,ite_true,ite_eq_right good]
        refine invoke li ?_ (by arith_step) (by arith_step)
        rw [resume,k_insertL]
        stop_step
    next right =>
      split
      next bad =>
        refine ⟨by arith_step,?_⟩
        enter_step
        simp only [dispatch,op_insert,ite_eq_right right,bad,ite_true]
        refine invoke rep ?_ (by arith_step) (by arith_step)
        rw [resume,k_inserted]
        stop_step
      next good =>
        refine ⟨by arith_step,?_⟩
        enter_step
        simp only [dispatch,op_insert,ite_eq_right right,ite_eq_right good]
        refine invoke ri ?_ (by arith_step) (by arith_step)
        rw [resume,k_insertR]
        stop_step

theorem retire_ok (t : Tree τ) (a : Path) :
    let z := Eval.retire t a
    Fires (.retire t a) 0 (8*z.time+2) (2*z.high+1) := by
  induction t generalizing a with
  | empty =>
    rw [Eval.retire]
    enter_step
    rw [dispatch,op_retire]
    stop_step
  | node n y l r il ir =>
    match a with
    | [] =>
      rw [Eval.retire]
      enter_step
      rw [dispatch,op_retire]
      refine invoke (il []) ?_ (by arith_step) (by arith_step)
      rw [resume,k_retire]
      exact jump (ir []) (by arith_step) (by arith_step)
    | true::a =>
      rw [Eval.retire]
      enter_step
      rw [dispatch,op_retire]
      exact jump (il a) (by arith_step) (by arith_step)
    | false::a =>
      rw [Eval.retire]
      enter_step
      rw [dispatch,op_retire]
      exact jump (ir a) (by arith_step) (by arith_step)


theorem route_ok (w : Params) {t : Tree τ} (bal : t.balanced) (s : Slots τ) (i : J τ) :
    let z := Eval.route w t s i
    z.value.2.1.length ≤ t.size ∧
    Fires (.route w t s i) z.value (16*z.code.time) (8*z.code.high) := by
  have len : (Eval.inserting (finish i) t).value.2.length ≤ t.size := by
    rw [(Eval.inserting_ok bal (finish i)).eq]
    obtain ⟨a,_,b⟩ := Eval.retire_ok bal (finish i)
    dsimp only
    omega
  simp only [Eval.route]
  refine ⟨len,?_⟩
  enter_step
  rw [dispatch,op_route]
  refine invoke (insert_ok _ bal).2 ?_ (by arith_step) (by arith_step)
  rw [resume,k_insertedAt]
  refine invoke (retire_ok ..) ?_ (by arith_step) (by arith_step)
  rw [resume,k_retired]
  refine invoke (assign_ok ..) ?_ (by arith_step) (by arith_step)
  rw [resume,k_assigned]
  stop_step

end Engine
end Interval.Live
