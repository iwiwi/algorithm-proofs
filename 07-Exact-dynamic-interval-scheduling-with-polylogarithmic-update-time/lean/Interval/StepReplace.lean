module

public import Interval.StepSelect

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

theorem flatten_ok {t : Tree τ} (bal : t.balanced) :
    let z := Eval.flatten t
    z.value.length = t.size ∧ Fires (.flatten t) z.value (8*z.code.time) (4*z.code.high) := by
  refine ⟨by rw [(Eval.flatten_ok bal).eq,bal.length],?_⟩
  induction t with
  | empty =>
    rw [Eval.flatten]
    enter_step
    rw [dispatch,op_flatten]
    stop_step
  | node n x l r il ir =>
    obtain ⟨_,_,_,bl,br⟩ := bal
    have lenL : (Eval.flatten l).value.length = l.size := by rw [(Eval.flatten_ok bl).eq,bl.length]
    have lenR : (Eval.flatten r).value.length = r.size := by rw [(Eval.flatten_ok br).eq,br.length]
    rw [Eval.flatten]
    enter_step
    rw [dispatch,op_flatten]
    refine invoke (il bl) ?_ (by arith_step) (by arith_step)
    rw [resume,k_flatL]
    refine invoke (ir br) ?_ (by arith_step) (by arith_step)
    rw [resume,k_flatR]
    exact jump (concat_ok ..) (by arith_step) (by arith_step)

theorem inject_ok (x : Token τ) (xs : Toks τ) :
    let z := Eval.inject x xs
    z.value.length = xs.length+1 ∧
    Fires (.inject x xs) z.value (4*z.code.time) (2+xs.length) := by
  induction xs with
  | nil =>
    rw [Eval.inject]
    refine ⟨rfl,?_⟩
    enter_step
    rw [dispatch,op_inject]
    stop_step
  | cons y ys ih =>
    obtain ⟨len,go⟩ := ih
    rw [Eval.inject]
    split
    next a =>
      simp only [Eval.duplicate]
      refine ⟨rfl,?_⟩
      enter_step
      simp only [dispatch,op_inject,a,ite_true]
      stop_step
    next a =>
      refine ⟨by arith_step,?_⟩
      enter_step
      simp only [dispatch,op_inject,ite_eq_right a]
      refine invoke go ?_ (by arith_step) (by arith_step)
      rw [resume,k_map]
      stop_step

theorem replace_ok {t : Tree τ} (bal : t.balanced) (x : Token τ) :
    let z := Eval.replaceTree t x
    Fires (.replace t x) z.value.tree (8*z.code.time) (4*z.code.high) := by
  obtain ⟨len,go⟩ := flatten_ok bal
  simp only [Eval.replaceTree]
  enter_step
  rw [dispatch,op_replace]
  refine invoke go ?_ (by arith_step) (by arith_step)
  rw [resume,k_inject]
  refine invoke (inject_ok ..).2 ?_ (by arith_step) (by arith_step)
  rw [resume,k_replaced]
  exact jump (select_ok ..) (by arith_step) (by arith_step)

end Engine
end Interval.Live
