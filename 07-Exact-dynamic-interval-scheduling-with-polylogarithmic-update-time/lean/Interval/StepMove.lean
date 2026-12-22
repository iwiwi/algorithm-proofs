module

public import Interval.StepRevise

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

theorem Fires.starts {a : Port} {q : Req τ a} {v : Payload τ a} {t g : Nat}
    (r : Fires q v t g) : 1 ≤ t ∧ 1+q.buffers ≤ g := by
  obtain ⟨n,h,trip,lt,le⟩ := r
  have init := trip.initial
  simp only [Instr.space] at init
  exact ⟨by cases trip; omega, Nat.le_trans init le⟩

theorem move_ok (w : Params) (z : Fence τ) (path : Path) (t : Tree τ) (h : Heap τ)
    (u : Rgn τ) (s : Base τ) :
    let v := Phys.moving w z path t h u s
    Fires (.move w z path t h u s) (erase v) (180*v.code.time) (80*v.code.high) := by
  induction path generalizing z t h u s with
  | nil =>
    obtain ⟨len,r⟩ := enumerate_ok h (h.length+1) u.bag
    obtain ⟨pos,room⟩ := Fires.starts r
    change 1+0 ≤ _ at room
    rw [Phys.moving]
    enter_step
    rw [dispatch,op_move]
    refine invoke r ?_ (by arith_step) (by arith_step)
    rw [resume,k_rebuild]
    exact jump (construct_ok ..) (by arith_step) (by arith_step)
  | cons side path ih =>
    cases t with
    | empty =>
      cases side <;> rw [Phys.moving] <;> enter_step <;> rw [dispatch,op_move] <;> stop_step
    | node _ x l r =>
      cases side <;> rw [Phys.moving] <;> enter_step <;> rw [dispatch,op_move] <;>
        refine invoke (ih _ _ _ _ _) ?_ (by arith_step) (by arith_step)
      · rw [resume,k_moveR]
        stop_step
      · rw [resume,k_moveL]
        stop_step

theorem sweep_ok (g : Heap τ) (t : Tree τ) (h : Heap τ) (u : Rgn τ) (s : Base τ) :
    let v := Phys.sweeping g t h u s
    Fires (.sweep g t h u s) (erase v) (160*v.code.time) (80*v.code.high) := by
  induction t generalizing h u s with
  | empty =>
    rw [Phys.sweeping]
    cases e : Phys.cargo g u.bag <;> enter_step <;>
      simp only [dispatch,op_sweep,e] <;> stop_step
  | node _ x l r il ir =>
    rw [Phys.sweeping]
    split
    next zero =>
      enter_step
      simp only [dispatch,op_sweep,zero,ite_true]
      stop_step
    next pos =>
      enter_step
      simp only [dispatch,op_sweep,ite_eq_right pos]
      refine invoke (il _ _ _) ?_ (by arith_step) (by arith_step)
      simp only [resume,k_sweepL,erase]
      refine invoke (ir _ _ _) ?_ (by arith_step) (by arith_step)
      simp only [resume,k_sweepR,erase]
      refine invoke (copy_ok ..) ?_ (by arith_step) (by arith_step)
      rw [resume,k_makeNode]
      stop_step

end Engine
end Interval.Live
