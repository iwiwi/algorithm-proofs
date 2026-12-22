module

public import Interval.StepPlan

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

def charged (z : Phys.Update τ) : Built τ (Packet (Two τ)) :=
  ⟨z.mem,⟨z.value.out,z.code.time⟩⟩

def tailTrace (h : Heap τ) (s : Sources τ) (b : Batch τ) :=
  let m := planning b.leaves b.leaves b.actions
  let r := Phys.assembling h m.value.plan s
  call (.hold b.leaves m.code ⋄ .hold m.value.ticks r.code)

theorem compile_ok (h : Heap τ) (s : Sources τ) (b : Proc (Batch τ)) (cp : Bool)
    (len : b.value.actions.length = b.value.leaves)
    (bill : cp = true → b.value.time = b.code.time) :
    let z := Phys.compiling h s b
    let c := tailTrace h s b.value
    Fires (.compile h s cp (if cp then b.value else unpriced b.value))
      (if cp then charged z else erase z) (64*c.time) (64*c.high) := by
  obtain ⟨_,p,t,bound,go⟩ := plan_ok b.value.leaves b.value.leaves b.value.actions
  cases cp <;> simp only [Bool.false_eq_true,ite_false,ite_true,unpriced,tailTrace] <;>
    enter_step <;> rw [dispatch,op_compile] <;>
    refine invoke go ?_ (by arith_step) (by arith_step) <;>
    rw [resume,k_planned] <;>
    refine invoke (assemble_ok ..) ?_ (by arith_step) (by arith_step) <;>
    rw [resume,k_compiled]
  · stop_step
  · refine finishStep ?_ (by arith_step) (by arith_step)
    simp only [ite_true,charged,Phys.compiling,meter,Trace.time,call_time,Nat.add_assoc,bill rfl,t]


theorem repair_ok (h : Heap τ) (w : Params) (x : Point τ) (s : Sources τ) (t : Test τ) (yes : Bool) :
    let z := if yes then Phys.repairing h w x (t.run h) s else Phys.idle h
    Fires (.repair h w x s t yes) (erase z) (128*z.code.time+4) (64*z.code.high+1) := by
  cases yes with
  | false =>
    simp only [Bool.false_eq_true,ite_false,Phys.idle]
    enter_step
    rw [dispatch,op_repair]
    stop_step
  | true =>
    obtain ⟨len,_,go⟩ := emit_ok h t (fuel w) .bot x []
    simp only [List.length_nil,Nat.zero_add] at len
    have r := compile_ok h s _ false len (by simp)
    simp only [ite_true,Phys.repairing,Phys.compiling]
    enter_step
    simp only [dispatch,op_repair,ite_true]
    refine invoke go ?_ (by arith_step) (by arith_step)
    rw [resume,k_compile]
    simp only [Bool.false_eq_true,ite_false,tailTrace,Phys.compiling] at r
    exact jump r (by arith_step) (by arith_step)

theorem copy_ok (g h : Heap τ) (m : Two τ) (base : Ptr τ) :
    let z := Phys.copying g h m base
    Fires (.copy g h m base) (charged z) (128*z.code.time+4) (64*z.code.high+1) := by
  simp only [Phys.copying]
  split
  next yes =>
    obtain ⟨len,_,time,go⟩ := send_ok g .bot (g.length+1) m.mask []
    simp only [List.length_nil,Nat.zero_add] at len
    have r := compile_ok h (Phys.initial base) _ true len (fun _ => time)
    simp only [Phys.compiling]
    enter_step
    simp only [dispatch,op_copy,yes,ite_true]
    refine invoke go ?_ (by arith_step) (by arith_step)
    rw [resume,k_compile]
    simp only [ite_true,tailTrace,Phys.compiling] at r
    exact jump r (by arith_step) (by arith_step)
  next no =>
    simp only [Phys.idle]
    enter_step
    simp only [dispatch,op_copy,ite_eq_right no]
    stop_step

end Engine
end Interval.Live
