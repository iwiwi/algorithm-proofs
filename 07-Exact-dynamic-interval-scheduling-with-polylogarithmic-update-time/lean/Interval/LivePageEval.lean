module

public import Interval.LiveConsume

@[expose] public section

namespace Interval.Live
open Direct
open Direct.Rope
variable {τ : Domain}

namespace Eval

/-- Fold counters bottom up. The left subplan stays live while the
right subplan is gathered. Command storage goes away before assembly,
which sees only the completed plan and the three input roots. -/
def compiling (s : Input τ) (b : Proc (Batch τ)) : Proc (Patch τ) :=
  let m := planning b.value.leaves b.value.leaves b.value.actions
  let r := assembling m.value.plan s
  let z : Patch τ := ⟨r.value,1+b.value.time+m.value.ticks+r.code.time,
    1+2*m.value.ticks+r.code.time⟩
  ⟨z,call (b.code ⋄ .hold b.value.leaves m.code ⋄ .hold m.value.ticks r.code)⟩

theorem compiling_ok {b : Proc (Batch τ)} {bc : Batch τ} {d : Nat}
    (ok : Exact b bc bc.time (d+bc.leaves)) (s : Input τ) :
    let z := compile s bc
    Exact (compiling s b) z z.work (d+z.heap) := by
  obtain ⟨a,u,v⟩ := ok
  obtain ⟨⟨e,t,h⟩,_,enough⟩ :=
    planning_ok bc.leaves bc.leaves bc.actions (Nat.le_refl _)
  obtain ⟨q,w,c⟩ := assembling_ok (gather bc.leaves bc.leaves bc.actions).plan s
  simp only [compiling,compile,a,e,q,w]
  exact ⟨rfl,by simp only [call_time,Trace.time,u,t,w,Nat.add_assoc],
    by simp only [call_high,Trace.high]; omega⟩

def repairing (w : Params) (x : Point τ) (f : Decider τ) (s : Input τ) :=
  compiling s (commands f (fuel w) .bot x [])

abbrev PageWork (w : Params) (p : Proc (Patch τ)) (z : Patch τ) :=
  Exact p z z.work (fuel w+1+z.heap)

theorem repairing_ok (w : Params) (x : Point τ)
    {f : Decider τ} {test : DecideAt τ} {ticks : Tick.Price τ}
    (ok : Decides f test ticks) (s : Input τ) :
    PageWork w (repairing w x f s) (Live.repair w x test ticks s) :=
  compiling_ok (commands_ok ok (fuel w) .bot x []).1 s

def make (w : Params) (x : Point τ) (base : Rope τ) (u v : Face τ) (yes : Bool) :=
  if yes then repairing w x (combining u v) (newInput base) else now (skip τ)

def change (w : Params) (x : Point τ) (old : Table τ) (base : Rope τ)
    (u v : Face τ) (y : Point τ) (yes : Bool) :=
  if yes then repairing w x (changing old.full y (combining u v)) ⟨old,base⟩
  else now (skip τ)

theorem make_ok (w : Params) (x : Point τ) (base : Rope τ) (u v : Face τ) (yes : Bool) :
    PageWork w (make w x base u v yes) (freshPage w x base u v yes) := by
  unfold make freshPage
  split
  · exact repairing_ok w x (combining_ok u v) _
  · exact ⟨rfl,rfl,Nat.zero_le _⟩

theorem change_ok (w : Params) (x : Point τ) (old : Table τ) (base : Rope τ)
    (u v : Face τ) (y : Point τ) (yes : Bool) :
    PageWork w (change w x old base u v y yes) (editPage w x old base u v y yes) := by
  unfold change editPage
  split
  · exact repairing_ok w x (changing_ok (combining_ok u v) old.full y) _
  · exact ⟨rfl,rfl,Nat.zero_le _⟩

def copying (old : Table τ) (base : Rope τ) :=
  if old.full.sample.isSome then compiling (newInput base) (sending .bot old.mask [])
  else now (skip τ)

theorem copying_ok (old : Table τ) (base : Rope τ) :
    let y := copyPage old base
    Exact (copying old base) y y.work (3*y.work) := by
  simp only [copyPage,copying]
  split
  · obtain ⟨e,t,h⟩ := compiling_ok (sending_ok .bot old.mask []).1 (newInput base)
    exact ⟨e,t,by simp only [compile] at *; omega⟩
  · exact ⟨rfl,rfl,Nat.zero_le _⟩

end Eval
end Interval.Live
