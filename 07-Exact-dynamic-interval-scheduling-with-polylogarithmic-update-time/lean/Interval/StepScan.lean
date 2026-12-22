module

public import Interval.StepAssemble

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

theorem point_ok (h : Heap τ) (x : Point τ) (n : Nat) (p : Ptr τ) :
    let ex := Phys.point h x n p
    Fires (.point h x n p) ex.value (4*ex.code.time) 1 := by
  induction n generalizing p with
  | zero =>
    rw [Phys.point]
    enter_step
    simp only [dispatch,op_point]
    stop_step
  | succ n ih =>
    rw [Phys.point]
    cases e : Phys.peek h p with
    | run v =>
      enter_step
      simp only [dispatch,op_point,e]
      stop_step
    | node _ _ _ k l r =>
      dsimp only
      split
      next yes =>
        enter_step
        simp only [dispatch,op_point,e,yes,ite_true]
        exact jump (ih l) (by arith_step) (Nat.le_refl _)
      next no =>
        enter_step
        simp only [dispatch,op_point,e,ite_eq_right no]
        exact jump (ih r) (by arith_step) (Nat.le_refl _)

theorem suffix_ok (h : Heap τ) (x : Point τ) (n : Nat) (p : Ptr τ) (a : Tag τ) :
    let ex := Phys.suffix h x n p a
    Fires (.suffix h x n p a) ex.value (4*ex.code.time) 1 := by
  induction n generalizing p a with
  | zero =>
    rw [Phys.suffix]
    enter_step
    simp only [dispatch,op_suffix]
    stop_step
  | succ n ih =>
    rw [Phys.suffix]
    cases e : Phys.peek h p with
    | run v =>
      enter_step
      simp only [dispatch,op_suffix,e]
      stop_step
    | node _ _ _ k l r =>
      dsimp only
      split
      next yes =>
        enter_step
        simp only [dispatch,op_suffix,e,yes,ite_true]
        exact jump (ih l _) (by arith_step) (Nat.le_refl _)
      next no =>
        enter_step
        simp only [dispatch,op_suffix,e,ite_eq_right no]
        exact jump (ih r a) (by arith_step) (Nat.le_refl _)

theorem prefixPart_ok (h : Heap τ) (x : Point τ) (n : Nat) (p : Ptr τ) (a : Tag τ) :
    let ex := Phys.prefixPart h x n p a
    Fires (.prefixPart h x n p a) ex.value (4*ex.code.time) 1 := by
  induction n generalizing p a with
  | zero =>
    rw [Phys.prefixPart]
    enter_step
    simp only [dispatch,op_prefixPart]
    stop_step
  | succ n ih =>
    rw [Phys.prefixPart]
    cases e : Phys.peek h p with
    | run v =>
      enter_step
      simp only [dispatch,op_prefixPart,e]
      stop_step
    | node _ _ _ k l r =>
      dsimp only
      split
      next yes =>
        enter_step
        simp only [dispatch,op_prefixPart,e,yes,ite_true]
        exact jump (ih l a) (by arith_step) (Nat.le_refl _)
      next no =>
        enter_step
        simp only [dispatch,op_prefixPart,e,ite_eq_right no]
        exact jump (ih r _) (by arith_step) (Nat.le_refl _)

theorem inverse_ok (h : Heap τ) (k : Nat) (z : Point τ) (n : Nat) (p : Ptr τ) (a : Point τ) :
    let ex := Phys.inverse h k z n p a
    Fires (.inverse h k z n p a) ex.value (4*ex.code.time) 1 := by
  induction n generalizing p a with
  | zero =>
    rw [Phys.inverse]
    enter_step
    simp only [dispatch,op_inverse]
    stop_step
  | succ n ih =>
    rw [Phys.inverse]
    cases e : Phys.peek h p with
    | run v =>
      cases v <;> (enter_step; simp only [dispatch,op_inverse,e]; stop_step)
    | node _ _ _ y l r =>
      dsimp only
      split
      next yes =>
        enter_step
        simp only [dispatch,op_inverse,e,yes,ite_true]
        exact jump (ih l a) (by arith_step) (Nat.le_refl _)
      next no =>
        enter_step
        simp only [dispatch,op_inverse,e,ite_eq_right no]
        exact jump (ih r y) (by arith_step) (Nat.le_refl _)

theorem locate_ok (h : Heap τ) (x : Point τ) (n : Nat) (p : Ptr τ) :
    let ex := Phys.locate h x n p
    Fires (.locate h x n p) ex.value (4*ex.code.time) 1 := by
  induction n generalizing p with
  | zero =>
    rw [Phys.locate]
    enter_step
    simp only [dispatch,op_locate]
    stop_step
  | succ n ih =>
    rw [Phys.locate]
    cases e : Phys.peekD h p with
    | blank =>
      enter_step
      simp only [dispatch,op_locate,e]
      stop_step
    | job x t =>
      enter_step
      simp only [dispatch,op_locate,e]
      stop_step
    | node _ _ l r =>
      dsimp only
      split
      next yes =>
        enter_step
        simp only [dispatch,op_locate,e,yes,ite_true]
        exact jump (ih l) (by arith_step) (Nat.le_refl _)
      next no =>
        enter_step
        simp only [dispatch,op_locate,e,ite_eq_right no]
        exact jump (ih r) (by arith_step) (Nat.le_refl _)

theorem earlier_ok (h : Heap τ) (y : Point τ) (n : Nat) (p : Ptr τ) (a : Point τ) :
    let ex := Phys.earlier h y n p a
    Fires (.earlier h y n p a) ex.value (4*ex.code.time) 1 := by
  induction n generalizing p a with
  | zero =>
    rw [Phys.earlier]
    enter_step
    simp only [dispatch,op_earlier]
    stop_step
  | succ n ih =>
    rw [Phys.earlier]
    cases e : Phys.peekD h p with
    | blank =>
      enter_step
      simp only [dispatch,op_earlier,e]
      stop_step
    | job x t =>
      enter_step
      simp only [dispatch,op_earlier,e]
      stop_step
    | node _ k l r =>
      dsimp only
      split
      next yes =>
        enter_step
        simp only [dispatch,op_earlier,e,yes,ite_true]
        exact jump (ih r _) (by arith_step) (Nat.le_refl _)
      next no =>
        enter_step
        simp only [dispatch,op_earlier,e,ite_eq_right no]
        exact jump (ih l a) (by arith_step) (Nat.le_refl _)


end Engine
end Interval.Live
