module

public import Interval.StepProgram

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

variable {a b : Port} {x : Instr τ a} {v : Payload τ a} {y : Payload τ b}
  {t m h g : Nat} {q : Req τ a} {k : Frame τ a b}

abbrev Pass (x : Instr τ a) (v : Payload τ a) (t h : Nat) :=
  Bound (program τ) x v t h

abbrev Fires (q : Req τ a) (v : Payload τ a) (t h : Nat) :=
  Pass (.go q) v t h

theorem launch (body : Pass (dispatch q) v (t-1) h)
    (time : 1 ≤ t) (space : 1+q.buffers ≤ h) : Fires q v t h :=
  (Bound.go (P:=program τ) (q:=q) body).relax (by omega) (by omega)

theorem invoke (r : Fires q v t h) (c : Pass (resume k v) y (m-(1+t)) g)
    (time : 1+t ≤ m) (space : h+k.charge ≤ g) :
    Pass (.push q k) y m g :=
  (Bound.push (k:=k) r c).relax (by omega) (by omega)

theorem finishStep (eq : x = .ret v) (time : 1 ≤ t)
    (space : 1+resultCells a v ≤ h) : Pass x v t h := by
  rw [eq]
  exact (Bound.ret v).relax time space

theorem jump (r : Fires q v t h) (time : t ≤ m) (space : h ≤ g) :
    Pass (.go q) v m g := r.relax time space

theorem jumpEq {w : Payload τ a} (r : Fires q v t h) (eq : v = w)
    (time : t ≤ m) (space : h ≤ g) : Pass (.go q) w m g := by
  subst w; exact r.relax time space

macro "arith_step" : tactic =>
  `(tactic| (simp (config := {failIfUnchanged := false}) only [Frame.charge,Frame.buffers,Req.buffers,resultCells,
    Eval.output,Eval.descend,Eval.Proc.pure,Phys.Op.only,Phys.Op.same,Phys.mark,Engine.meter,
    Engine.stamp,Engine.erase,Trace.time,Trace.high,Eval.call_time,Eval.call_high,
    Eval.leaf_time,Eval.leaf_high,Eval.scan_time,Eval.scan_high,Nat.add_assoc,
    List.length_cons,List.length_nil,Nat.add_zero,Nat.zero_add]; omega))

macro "enter_step" : tactic =>
  `(tactic| refine launch ?_ (by arith_step) (by arith_step))

macro "stop_step" : tactic =>
  `(tactic| refine finishStep (by first | rfl | simp [Engine.meter,Phys.mark,Engine.stamp,
    Phys.Op.only,Engine.erase,Eval.Proc.pure,Trace.time,Nat.add_assoc])
    (by arith_step) (by arith_step))

end Engine
end Interval.Live
