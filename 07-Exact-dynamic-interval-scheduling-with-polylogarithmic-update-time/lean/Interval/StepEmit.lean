module

public import Interval.StepDecide

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

def unpriced (b : Batch τ) : Batch τ := ⟨b.actions,b.leaves,0⟩

theorem emit_ok (h : Heap τ) (t : Test τ) (n : Nat) (x y : Point τ) (rest : Commands τ) :
    let b := Eval.commands (t.run h) n x y rest
    b.value.actions.length = rest.length + b.value.leaves ∧
    b.value.leaves ≤ b.code.high ∧
    Fires (.emit h t n x y rest) (unpriced b.value)
      (128*b.code.time) (8*b.code.high+rest.length) := by
  induction n generalizing x y rest with
  | zero =>
    rw [Eval.commands]
    refine ⟨rfl,by arith_step,?_⟩
    enter_step
    rw [dispatch,op_emit]
    simp only [unpriced]
    stop_step
  | succ n ih =>
    rw [Eval.commands]
    cases e : (t.run h x y).value with
    | use c =>
      refine ⟨rfl,by arith_step,?_⟩
      enter_step
      rw [dispatch,op_emit]
      refine invoke (choose_ok ..) ?_ (by arith_step) (by arith_step)
      simp only [resume,k_choice,e,unpriced]
      stop_step
    | cut k =>
      obtain ⟨rl,rh,r⟩ := ih k y rest
      obtain ⟨ll,lh,l⟩ := ih x k.prev (Eval.commands (t.run h) n k y rest).value.actions
      refine ⟨by arith_step,by arith_step,?_⟩
      enter_step
      rw [dispatch,op_emit]
      refine invoke (choose_ok ..) ?_ (by arith_step) (by arith_step)
      simp only [resume,k_choice,e]
      refine invoke r ?_ (by arith_step) (by arith_step)
      simp only [resume,k_emitR,unpriced]
      refine invoke l ?_ (by arith_step) (by arith_step)
      simp only [resume,k_emitL,unpriced]
      stop_step

theorem send_ok (h : Heap τ) (a : Point τ) (n : Nat) (p : Ptr τ) (rest : Commands τ) :
    let b := Phys.sending h a n p rest
    b.value.actions.length = rest.length + b.value.leaves ∧
    b.value.leaves ≤ b.code.high ∧
    b.value.time = b.code.time ∧
    Fires (.send h a n p rest) b.value (8*b.code.time) (8*b.code.high+rest.length) := by
  induction n generalizing a p rest with
  | zero =>
    rw [Phys.sending]
    refine ⟨rfl,by arith_step,rfl,?_⟩
    enter_step
    rw [dispatch,op_send]
    stop_step
  | succ n ih =>
    rw [Phys.sending]
    cases e : Phys.peek h p with
    | run v =>
      refine ⟨rfl,by arith_step,rfl,?_⟩
      enter_step
      simp only [dispatch,op_send,e]
      stop_step
    | node _ _ _ k l r =>
      obtain ⟨rl,rh,rt,ri⟩ := ih k r rest
      obtain ⟨ll,lh,lt,li⟩ := ih a l (Phys.sending h k n r rest).value.actions
      refine ⟨by arith_step,by arith_step,by arith_step,?_⟩
      enter_step
      simp only [dispatch,op_send,e]
      refine invoke ri ?_ (by arith_step) (by arith_step)
      rw [resume,k_sendR]
      refine invoke li ?_ (by arith_step) (by arith_step)
      rw [resume,k_sendL]
      stop_step

end Engine
end Interval.Live
