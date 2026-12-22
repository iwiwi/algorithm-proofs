module

public import Interval.StepScan

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

theorem span_ok (h : Heap τ) (x y : Point τ) (n : Nat) (p : Ptr τ) :
    let v := Phys.span h x y n p
    Fires (.span h x y n p) v.value (4*v.code.time) 2 := by
  induction n generalizing p with
  | zero =>
    rw [Phys.span]
    enter_step
    simp only [dispatch,op_span]
    stop_step
  | succ n ih =>
    rw [Phys.span]
    cases e : Phys.peek h p with
    | run =>
      enter_step
      simp only [dispatch,op_span,e]
      stop_step
    | node _ _ _ k l r =>
      dsimp only
      split
      next a =>
        enter_step
        simp only [dispatch,op_span,e,a,ite_true]
        exact jump (ih l) (by arith_step) (Nat.le_refl _)
      next a =>
        split
        next b =>
          enter_step
          simp only [dispatch,op_span,e,ite_eq_right a,b,ite_true]
          refine invoke (suffix_ok ..) ?_ (by arith_step) (by arith_step)
          rw [resume,k_suffix]
          refine invoke (prefixPart_ok ..) ?_ (by arith_step) (by arith_step)
          rw [resume,k_pick]
          stop_step
        next b =>
          enter_step
          simp only [dispatch,op_span,e,ite_eq_right a,ite_eq_right b]
          exact jump (ih r) (by arith_step) (Nat.le_refl _)

theorem pair_ok (h : Heap τ) (p q : Ptr τ) (x : Point τ) :
    let v := Phys.onPair h p q x
    Fires (locatePair h p q x) v.value (4*v.code.time) 1 := by
  simp only [locatePair,Phys.onPair]
  split <;> exact jump (locate_ok ..) (by arith_step) (Nat.le_refl _)

theorem tall_ok (h : Heap τ) (u v : Rgn τ) :
    let x := Phys.tall h u v
    Fires (top h u v) x.value (4*x.code.time+4) 2 := by
  simp only [Phys.tall,top]
  cases e : (Phys.onPair h u.main.starts v.main.starts .bot).value with
  | none =>
    enter_step
    rw [dispatch,op_tall]
    refine invoke (pair_ok ..) ?_ (by arith_step) (by arith_step)
    simp only [resume,k_firstHit,e]
    stop_step
  | some k =>
    enter_step
    rw [dispatch,op_tall]
    refine invoke (pair_ok ..) ?_ (by arith_step) (by arith_step)
    simp only [resume,k_firstHit,e]
    refine invoke (pair_ok ..) ?_ (by arith_step) (by arith_step)
    rw [resume,k_isSome]
    stop_step

theorem observe_ok (h : Heap τ) (p q : Ptr τ) (x : Point τ) :
    let v := Phys.observe h p q x
    Fires (.observe h p q x) v.value (4*v.code.time+4) 2 := by
  simp only [Phys.observe]
  cases e : (Phys.point h x (h.length+1) p).value with
  | none =>
    enter_step
    rw [dispatch,op_observe]
    refine invoke (point_ok ..) ?_ (by arith_step) (by arith_step)
    simp only [resume,k_atPoint,e]
    refine invoke (locate_ok ..) ?_ (by arith_step) (by arith_step)
    rw [resume,k_atJob.eq_def]
    cases (Phys.locate h x (h.length+1) q).value <;> stop_step
  | some v =>
    enter_step
    rw [dispatch,op_observe]
    refine invoke (point_ok ..) ?_ (by arith_step) (by arith_step)
    simp only [resume,k_atPoint,e]
    stop_step

theorem view_ok (h : Heap τ) (u : Window τ) (x : Point τ) :
    let v := Phys.inspectFace h u x
    Fires (view h u x) v.value (4*v.code.time+4) 2 := observe_ok ..

end Engine
end Interval.Live
