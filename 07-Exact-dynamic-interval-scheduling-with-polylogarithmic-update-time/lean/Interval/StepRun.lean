module

public import Interval.StepPublication

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

theorem depth_ok (w : Params) :
    let p := Eval.param w
    Fires (.width (τ:=τ) w.n w.w) (Eval.width w.n w.w).value (4*p.code.time) (2*p.code.high) :=
  width_ok w.n w.w

theorem init_ok (w : Params) (xs : Jobs τ) :
    let p := Eval.param w
    let v := Phys.opening p.value xs
    let z := Phys.present v p
    Fires (.init w xs) (report z v.value.out false) (256*z.code.time) (128*z.code.high) := by
  let p := Eval.param w
  let v := Phys.opening p.value xs
  have front := build_ok p.value xs
  have len := (Fires.starts front).2
  rw [Req.buffers] at len
  unfold p at len front
  simp only [Phys.present,Phys.install,Phys.wrap]
  enter_step
  rw [dispatch,op_init]
  refine invoke (depth_ok w) ?_ (by arith_step) (by arith_step)
  rw [resume,k_started,parameters_ok]
  refine invoke front ?_ (by arith_step) (by arith_step)
  rw [resume,k_start]
  exact (answer_ok v 0 v.value.heap 0 0 v.value.out false).relax
    (by simp only [v,p]; arith_step) (by simp only [v,p]; arith_step)

theorem edit_ok (w : Params) (s : State τ) (e : Edit τ.T) (bal : s.ctl.tree.balanced) :
    let p := Eval.param w
    let v := Phys.staging p.value s.mem s.ctl e
    let z := Phys.publish p.value s v p
    Fires (.edit w s e) (report z v.value.out (retirement p.value s))
      (256*z.code.time) (128*z.code.high) := by
  simp only [Phys.publish]
  enter_step
  rw [dispatch,op_edit]
  refine invoke (depth_ok w) ?_ (by arith_step) (by arith_step)
  rw [resume,k_staged]
  simp only [parameters_ok]
  refine invoke (stage_ok _ _ _ _ bal) ?_ (by arith_step) (by arith_step)
  exact (settle_ok _ s _).relax (by arith_step) (by arith_step)

theorem query_ok (s : State τ) : Trip (program τ) (.go (.query s)) s.cached 2 1 :=
  Trip.go (P:=program τ) (q:=.query s) (v:=s.cached) (n:=1) (h:=1) (Trip.ret (P:=program τ) (a:=.number) s.cached)

end Engine
end Interval.Live
