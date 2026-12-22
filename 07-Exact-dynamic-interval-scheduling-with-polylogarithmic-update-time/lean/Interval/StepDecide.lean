module

public import Interval.StepSeek

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

theorem joinTest_ok (h : Heap τ) (u v : Window τ) (a b : Point τ) :
    let r := Phys.combining h u v a b
    Fires (.joinTest h u v a b) r.value (4*r.code.time+80) 5 := by
  simp only [Phys.combining,Eval.afterTwo,Eval.afterOne,Eval.now,Eval.splitOn]
  enter_step
  rw [dispatch,op_joinTest]
  refine invoke (view_ok ..) ?_ (by arith_step) (by arith_step)
  rw [resume,k_joinL]
  refine invoke (view_ok ..) ?_ (by arith_step) (by arith_step)
  rw [resume,k_joinR]
  split
  · refine invoke (seek_ok ..) ?_ (by arith_step) (by arith_step)
    rw [resume,k_splitOn]
    stop_step
  · refine invoke (view_ok ..) ?_ (by arith_step) (by arith_step)
    rw [resume,k_joinX]
    refine invoke (view_ok ..) ?_ (by arith_step) (by arith_step)
    rw [resume,k_joinY]
    dsimp only
    split
    · refine invoke (both_ok ..) ?_ (by arith_step) (by arith_step)
      rw [resume,k_splitOn]
      stop_step
    · split
      · stop_step
      · refine invoke (probe_ok ..) ?_ (by arith_step) (by arith_step)
        rw [resume,k_joinHit.eq_def]
        cases (Phys.probing h u v a b).value
        · stop_step
        · dsimp only
          split
          · stop_step
          · refine invoke (both_ok ..) ?_ (by arith_step) (by arith_step)
            rw [resume,k_splitOn]
            stop_step


set_option backward.isDefEq.respectTransparency false in
theorem changeTest_ok (h : Heap τ) (u v : Window τ) (old : Ptr τ) (y a b : Point τ) :
    let r := Phys.changing h old y (Phys.combining h u v) a b
    Fires (.changeTest h u v old y a b) r.value (4*r.code.time+100) 5 := by
  simp only [Phys.changing,Phys.plain,Eval.afterTwo,Eval.now,Eval.splitOn]
  enter_step
  rw [dispatch,op_changeTest]
  refine invoke (point_ok ..) ?_ (by arith_step) (by arith_step)
  rw [resume,k_changeL]
  refine invoke (point_ok ..) ?_ (by arith_step) (by arith_step)
  rw [resume,k_changeR]
  split
  · stop_step
  · split
    · rw [pickSide]
      refine invoke (inverse_ok ..) ?_ (by arith_step) (by arith_step)
      rw [resume,k_splitOn]
      stop_step
    · split
      · rw [pickSide]
        refine invoke (inverse_ok ..) ?_ (by arith_step) (by arith_step)
        rw [resume,k_splitOn]
        stop_step
      · split
        · split
          · exact jump (joinTest_ok ..) (by arith_step) (by arith_step)
          · rw [pickSide]
            refine invoke (inverse_ok ..) ?_ (by arith_step) (by arith_step)
            rw [resume,k_splitOn]
            stop_step
        · stop_step

def Test.run (t : Test τ) (h : Heap τ) : Decider τ :=
  match t.prior with
  | none => Phys.combining h t.u t.v
  | some (p,z) => Phys.changing h p z (Phys.combining h t.u t.v)

theorem choose_ok (h : Heap τ) (t : Test τ) (x y : Point τ) :
    let r := t.run h x y
    Fires (choose h t x y) r.value (4*r.code.time+100) 5 := by
  simp only [Test.run,choose]
  cases t.prior <;> dsimp only
  · exact (joinTest_ok ..).relax (by omega) (by omega)
  · exact changeTest_ok ..

end Engine
end Interval.Live
