module

public import Interval.StepQueries

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

theorem seek_ok (h : Heap τ) (u : Window τ) (k : Nat) (z : Point τ) :
    let r := Phys.seekFace h u k z
    Fires (.seek h u k z) r.value (4*r.code.time+4) 2 := by
  simp only [Phys.seekFace,Phys.tail]
  split
  next big =>
    enter_step
    simp only [dispatch,op_seek,big,ite_true]
    exact jump (inverse_ok ..) (by arith_step) (by arith_step)
  next small =>
    enter_step
    simp only [dispatch,op_seek,ite_eq_right small]
    refine invoke (inverse_ok ..) ?_ (by arith_step) (by arith_step)
    rw [resume,k_threshold]
    split
    next zero =>
      stop_step
    next pos =>
      refine invoke (earlier_ok ..) ?_ (by arith_step) (by arith_step)
      rw [resume,k_later]
      stop_step

theorem ask_ok (h : Heap τ) (u : Window τ) (a b : Point τ) (i j : Value τ) :
    let r := Phys.ask h u a b i j
    Fires (.ask h u a b i j) r.value (4*r.code.time+4) 3 := by
  simp only [Phys.ask]
  split
  next zero =>
    enter_step
    simp only [dispatch,op_ask,zero,ite_true]
    stop_step
  next pos =>
    split
    next one =>
      enter_step
      simp only [dispatch,op_ask,one,ite_true]
      refine invoke (locate_ok ..) ?_ (by arith_step) (by arith_step)
      rw [resume,k_filter]
      stop_step
    next high =>
      enter_step
      simp only [dispatch,op_ask,ite_eq_right pos,ite_eq_right high]
      refine invoke (span_ok ..) ?_ (by arith_step) (by arith_step)
      rw [resume,k_last]
      stop_step

theorem both_ok (h : Heap τ) (u v : Window τ) (c k : Nat) (z : Point τ) :
    let r := Phys.both h u v c k z
    Fires (.both h u v c k z) r.value (4*r.code.time+12) 3 := by
  simp only [Phys.both]
  enter_step
  rw [dispatch,op_both]
  refine invoke (seek_ok ..) ?_ (by arith_step) (by arith_step)
  rw [resume,k_both]
  exact jump (seek_ok ..) (by arith_step) (by arith_step)


theorem probe_ok (h : Heap τ) (u v : Window τ) (a b : Point τ) :
    let r := Phys.probing h u v a b
    Fires (.probe h u v a b) r.value (4*r.code.time+32) 4 := by
  simp only [Phys.probing]
  cases e : (Phys.ask h u a b (Phys.inspectFace h u a).value (Phys.inspectFace h u b).value).value <;>
    enter_step <;> rw [dispatch,op_probe] <;>
    refine invoke (view_ok ..) ?_ (by arith_step) (by arith_step) <;>
    rw [resume,k_probeFirst] <;>
    refine invoke (view_ok ..) ?_ (by arith_step) (by arith_step) <;>
    rw [resume,k_probeSecond] <;>
    refine invoke (ask_ok ..) ?_ (by arith_step) (by arith_step) <;>
    simp only [resume,k_probeHit,e] <;>
    refine invoke (view_ok ..) ?_ (by arith_step) (by arith_step)
  · rw [resume,k_probeL]
    refine invoke (view_ok ..) ?_ (by arith_step) (by arith_step)
    rw [resume,k_probeR]
    exact jump (ask_ok ..) (by arith_step) (by arith_step)
  · rw [resume,k_probeValue]
    stop_step

end Engine
end Interval.Live
