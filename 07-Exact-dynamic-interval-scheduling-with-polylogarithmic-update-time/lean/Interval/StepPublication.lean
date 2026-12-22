module

public import Interval.StepEpoch

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

def report (z : Publication τ) (mid : Ctl τ) (retired : Bool) : Done τ :=
  ⟨z.state,z.dropped,mid,retired⟩

theorem answer_ok (p : Operation τ) (a seed delta dropped : Nat) (mid : Ctl τ) (retired : Bool) :
    let z := Phys.answer p a seed delta dropped
    Pass (finishWith (erase p) a seed delta dropped mid retired) (report z mid retired)
      (16*z.code.time) (4*z.code.high) := by
  simp only [finishWith,erase,Phys.answer]
  refine invoke (read_ok ..) ?_ (by arith_step) (by arith_step)
  rw [resume,k_finish]
  stop_step

theorem install_ok (q : Req τ .operation) (p : Operation τ)
    (a dropped : Nat) (mid : Ctl τ) (retired : Bool)
    (go : Fires q (erase p) (192*p.code.time+4) (96*p.code.high+1)) :
    let z := Phys.install p a dropped
    Pass (.push q (.install a dropped mid retired)) (report z mid retired)
      (200*z.code.time) (96*z.code.high) := by
  simp only [Phys.install,Phys.wrap]
  refine invoke go ?_ (by arith_step) (by arith_step)
  rw [resume,k_install]
  exact (answer_ok p a p.value.heap 0 dropped mid retired).relax
    (by arith_step) (by arith_step)

def retirement (w : Params) (s : State τ) :=
  if s.age+1 < w.n then false else true

set_option backward.isDefEq.respectTransparency false in
theorem settle_ok (w : Params) (s : State τ) (v : Operation τ) :
    let z := Phys.settle w s v
    Pass (resume (.settle w s.age s.seed s.delta) (erase v))
      (report z v.value.out (retirement w s)) (200*z.code.time) (96*z.code.high) := by
  simp only [Phys.settle,resume,k_settle,retirement,erase]
  split
  · split
    · exact (answer_ok v (s.age+1) s.seed (s.delta+v.value.heap) 0 v.value.out false).relax
        (by arith_step) (by arith_step)
    · exact install_ok _ _ _ _ _ _ ((refresh_ok v.mem v.value.out).relax
        (by arith_step) (by arith_step))
  · exact install_ok _ _ _ _ _ _ ((reset_ok w v.mem v.value.out).relax
      (by arith_step) (by arith_step))

end Engine
end Interval.Live
